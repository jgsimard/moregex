"""Generate the required Unicode 16 scalar sets from pinned UCD sources."""
import argparse
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'scripts/unicode/16.0.0'
HASHES = {
    "CaseFolding.txt": "6f1f9c588eb4a5c718d9e8f93b782685e5c7fec872cf05e8e6878053599e09bb",
    'UnicodeData.txt': 'ff58e5823bd095166564a006e47d111130813dcf8bf234ef79fa51a870edb48f',
    'DerivedCoreProperties.txt': '39d35161f2954497f69e08bdb9e701493f476a3d30222de20028feda36c1dabd',
    'PropList.txt': '53d614508e2a0b2305a8aa21cd60d993de9326cdf65993660dfcce4503548583',
}


def property_pages(sets):
    # Each scalar gets four membership bits. Share equal 256-scalar pages
    # across the entire Unicode space, including the all-zero page.
    names = ('LETTER', 'DIGIT', 'SPACE', 'WORD')
    flags = bytearray(0x110000)
    for bit, name in enumerate(names):
        for scalar in sets[name]:
            flags[scalar] |= 1 << bit
    pages = []
    page_ids = {}
    index = []
    for start in range(0, len(flags), 256):
        page = bytes(flags[start:start + 256])
        if page not in page_ids:
            page_ids[page] = len(pages)
            pages.append(page)
        index.append(page_ids[page])
    assert len(pages) <= 256, 'Unicode property page index needs a wider encoding'
    # A..P encodes a nibble as a single valid UTF-8 byte. Static strings then
    # need neither runtime decoding of hex numbers nor runtime allocation.
    encoded_index = ''.join(chr(65 + (page >> 4)) + chr(65 + (page & 15))
                            for page in index)
    encoded_pages = ''.join(chr(65 + flag) for page in pages for flag in page)
    lines = ['# Shared paged membership flags: LETTER=1, DIGIT=2, SPACE=4, WORD=8.']
    for bit, name in enumerate(names):
        lines.append(f'comptime _UNICODE_FLAG_{name} = {1 << bit}')
    lines.append('')
    for name, encoded in (('INDEX', encoded_index), ('PAGES', encoded_pages)):
        lines.append(f'comptime _UNICODE_PROPERTY_{name} = StaticString(')
        lines += ['    "' + encoded[i:i + 96] + '"'
                  for i in range(0, len(encoded), 96)]
        lines += [')', '']
    lines += ['''
@inline(.always)
def _unicode_property_flags(scalar: Int) -> Int:
    if scalar < 0 or scalar > 0x10FFFF:
        return 0
    var offset = (scalar >> 8) * 2
    var page = ((Int(_UNICODE_PROPERTY_INDEX.as_bytes()[offset]) - 65) << 4) | (
        Int(_UNICODE_PROPERTY_INDEX.as_bytes()[offset + 1]) - 65
    )
    return (
        Int(_UNICODE_PROPERTY_PAGES.as_bytes()[(page << 8) + (scalar & 255)])
        - 65
    )
''']
    return lines


def generate():
    sources = {}
    for name, digest in HASHES.items():
        raw = (BASE / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f'Unicode source checksum mismatch: {name}')
        sources[name] = raw.decode()
    sets = {name: set() for name in ('LETTER', 'DIGIT', 'SPACE', 'WORD')}
    first = None
    for line in sources['UnicodeData.txt'].splitlines():
        fields = line.split(';')
        value, name, category = int(fields[0],16), fields[1], fields[2]
        if name.endswith(', First>'):
            first = value
            continue
        low = first if name.endswith(', Last>') else value
        first = None
        values = range(low, value+1)
        if category.startswith('L'):
            sets['LETTER'].update(values)
        if category == 'Nd':
            sets['DIGIT'].update(values)
        if category.startswith('M') or category in ('Nd','Pc'):
            sets['WORD'].update(values)
    for file in ('DerivedCoreProperties.txt','PropList.txt'):
        for line in sources[file].splitlines():
            data = line.split('#')[0].strip()
            if not data: continue
            interval, prop, *_ = map(str.strip,data.split(';'))
            if prop not in ('Alphabetic','Join_Control','White_Space'): continue
            low, _, high = interval.partition('..')
            values = range(int(low,16),int(high or low,16)+1)
            sets['SPACE' if prop=='White_Space' else 'WORD'].update(values)
    for line in sources['CaseFolding.txt'].splitlines():
        data = line.split('#')[0].strip()
        if not data:
            continue
        key, status, mapping, _ = map(str.strip, data.split(';'))
        if status in {'C', 'S'}:
            left, right = int(key, 16), int(mapping, 16)
            for name in ('WORD', 'DIGIT', 'SPACE'):
                assert (left in sets[name]) == (right in sets[name]), (name, key, mapping)
    lines = ['"""Generated Unicode 16.0.0 scalar sets; do not edit.',
             'Source: UnicodeData.txt, DerivedCoreProperties.txt and PropList.txt.',
             'Generator: scripts/generate_unicode_properties.py.',
             'License: Unicode-3.0; see UNICODE-LICENSE.txt.', '"""', '']
    for name, values in sets.items():
        ranges=[]
        for value in sorted(values):
            if ranges and value == ranges[-1][1]+1:
                ranges[-1][1]=value
            else: ranges.append([value,value])
        encoded=''.join(f'{lo:06X}{hi:06X}' for lo,hi in ranges)
        lines += [f'comptime _UNICODE_{name} = StaticString(']
        lines += ['    "'+encoded[i:i+96]+'"' for i in range(0,len(encoded),96)]
        lines += [')','']
    lines += property_pages(sets)
    lines += ['''
def _property_hex(data: StaticString, offset: Int) -> Int:
    var value = 0
    for i in range(6):
        var byte = Int(data.as_bytes()[offset + i])
        value = (value << 4) | (byte - 48 if byte <= 57 else byte - 55)
    return value


def _property_contains(data: StaticString, scalar: Int) -> Bool:
    var low = 0
    var high = data.byte_length() // 12
    while low < high:
        var mid = (low + high) // 2
        if _property_hex(data, mid * 12 + 6) < scalar:
            low = mid + 1
        else:
            high = mid
    return (
        low < data.byte_length() // 12
        and _property_hex(data, low * 12) <= scalar
    )


def _append_property_ranges(
    data: StaticString, mut lows: List[Int], mut highs: List[Int]
):
    for offset in range(0, data.byte_length(), 12):
        lows.append(_property_hex(data, offset))
        highs.append(_property_hex(data, offset + 6))
''']
    return '\n'.join(lines)

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    target=ROOT/'moregex/_unicode_properties.mojo'
    result=generate()
    if args.check:
        if target.read_text()!=result: raise SystemExit('Unicode property tables need regeneration')
    else: target.write_text(result)
