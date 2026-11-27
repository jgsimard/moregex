"""Dispatch original KLV input to a cached native Mojo specialization.

This process only routes requests. Each native binary owns its timer and emits
rebar samples; Python, dispatch, and subprocess startup are never measured.
"""
import json
from pathlib import Path
import subprocess
import sys


def fields(raw):
    result = {}
    offset = 0
    while offset < len(raw):
        key_end = raw.index(b':', offset)
        length_end = raw.index(b':', key_end + 1)
        length = int(raw[key_end + 1:length_end])
        start = length_end + 1
        end = start + length
        if length < 0 or end >= len(raw) or raw[end:end + 1] != b'\n':
            raise ValueError('invalid KLV framing')
        result.setdefault(raw[offset:key_end].decode(), []).append(raw[start:end])
        offset = end + 1
    return result


def main():
    build = Path(__file__).resolve().parents[2] / 'build/rebar'
    manifest = json.loads((build / 'native-manifest.json').read_text())
    if sys.argv[1:] == ['--version']:
        print(manifest['version'])
        return
    if sys.argv[1:]:
        raise ValueError('usage: moregex-runner [--version]')
    raw = sys.stdin.buffer.read()
    data = fields(raw)
    patterns = [value.decode() for value in data.get('pattern', [])]
    model = data.get('model', [b''])[-1].decode()
    casei = data.get('case-insensitive', [b'false'])[-1].decode()
    unicode = data.get('unicode', [b'false'])[-1].decode()
    if casei not in ('true', 'false') or unicode not in ('true', 'false'):
        raise ValueError('invalid Boolean flag')
    for entry in manifest['entries']:
        if (entry['patterns'] == patterns and entry['model'] == model
                and entry['case_insensitive'] == (casei == 'true')
                and entry['unicode'] == (unicode == 'true')):
            result = subprocess.run([build / entry['binary']], input=raw, check=False)
            raise SystemExit(result.returncode)
    raise ValueError('pattern is not prepared; rebuild the moregex runner')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, IndexError, UnicodeError) as error:
        print(error, file=sys.stderr)
        raise SystemExit(1)
