"""Native rebar KLV input and timing for compile-time-specialized patterns."""

from std.benchmark import keep
from std.time import perf_counter_ns
from moregex import (
    Regex,
    RegexSet,
    count,
    count_spans,
    count_captures,
    grep,
    grep_captures,
)


struct Config(Movable):
    var patterns: List[String]
    var model: String
    var haystack: String
    var case_insensitive: Bool
    var unicode_mode: Bool
    var max_iters: Int
    var max_warmup_iters: Int
    var max_time: Int
    var max_warmup_time: Int

    def __init__(out self):
        self.patterns = List[String]()
        self.model = ""
        self.haystack = ""
        self.case_insensitive = False
        self.unicode_mode = False
        self.max_iters = 0
        self.max_warmup_iters = 0
        self.max_time = 0
        self.max_warmup_time = 0


def natural(value: String) raises -> Int:
    if value.byte_length() == 0:
        raise Error("expected a nonnegative integer")
    for byte in value.as_bytes():
        if Int(byte) < ord("0") or Int(byte) > ord("9"):
            raise Error("expected a nonnegative integer")
    var result = Int(value)
    if result < 0:
        raise Error("integer exceeds supported range")
    return result


def boolean(value: String) raises -> Bool:
    if value != "true" and value != "false":
        raise Error("expected true or false")
    return value == "true"


def read_config() raises -> Config:
    var raw: String
    with open("/dev/stdin", "r") as stream:
        raw = stream.read()
    var config = Config()
    var offset = 0
    var patterns = 0
    var haystacks = 0
    while offset < raw.byte_length():
        var key_end = raw.find(":", offset).or_else(-1)
        var length_end = raw.find(":", key_end + 1).or_else(-1)
        if key_end < offset or length_end < key_end + 1:
            raise Error("invalid KLV header")
        var key = String(raw[byte=offset:key_end])
        var length = natural(String(raw[byte = key_end + 1 : length_end]))
        var start = length_end + 1
        if length >= raw.byte_length() - start:
            raise Error("truncated KLV value")
        var end = start + length
        if Int(raw.as_bytes()[end]) != ord("\n"):
            raise Error("missing KLV newline")
        var value = String(raw[byte=start:end])
        offset = end + 1
        if key == "name":
            pass
        elif key == "model":
            config.model = value^
        elif key == "pattern":
            patterns += 1
            config.patterns.append(value^)
        elif key == "haystack":
            haystacks += 1
            config.haystack = value^
        elif key == "case-insensitive":
            config.case_insensitive = boolean(value)
        elif key == "unicode":
            config.unicode_mode = boolean(value)
        elif key == "max-iters":
            config.max_iters = natural(value)
        elif key == "max-warmup-iters":
            config.max_warmup_iters = natural(value)
        elif key == "max-time":
            config.max_time = natural(value)
        elif key == "max-warmup-time":
            config.max_warmup_time = natural(value)
        else:
            raise Error("unknown KLV key: " + key)
    if patterns < 1 or haystacks != 1:
        raise Error("expected at least one pattern and exactly one haystack")
    if (
        config.model != "count"
        and config.model != "count-spans"
        and config.model != "count-captures"
        and config.model != "grep"
        and config.model != "grep-captures"
    ):
        raise Error("unsupported benchmark model: " + config.model)
    return config^


@no_inline
def execute_once[regex: Regex, model: Int](text: String) raises -> Int:
    # An optimizer barrier keeps each invocation searching the runtime input.
    keep(text)
    comptime if model == 0:
        return count[regex](text)
    elif model == 1:
        return count_spans[regex](text)
    elif model == 2:
        return count_captures[regex](text)
    elif model == 3:
        return grep[regex](text)
    else:
        return grep_captures[regex](text)


@fieldwise_init
struct Sample(Copyable, Movable):
    var duration: Int
    var count: Int


def run[regex: Regex, model: Int](config: Config) raises:
    var start = perf_counter_ns()
    for _ in range(config.max_warmup_iters):
        keep(execute_once[regex, model](config.haystack))
        if perf_counter_ns() - start >= config.max_warmup_time:
            break

    var samples = List[Sample]()
    start = perf_counter_ns()
    for _ in range(config.max_iters):
        var sample_start = perf_counter_ns()
        var result = execute_once[regex, model](config.haystack)
        var elapsed = perf_counter_ns() - sample_start
        samples.append(Sample(Int(elapsed), result))
        if perf_counter_ns() - start >= config.max_time:
            break
    # Parsing, warmup, sample allocation, and CSV output are outside each sample.
    for sample in samples:
        print(String(sample.duration) + "," + String(sample.count))


@no_inline
def execute_once[patterns: RegexSet, model: Int](text: String) raises -> Int:
    keep(text)
    comptime assert (
        model == 0 or model == 1
    ), "multi-pattern models support counts and spans"
    comptime if model == 0:
        return count[patterns](text)
    else:
        return count_spans[patterns](text)


def run[regex: RegexSet, model: Int](config: Config) raises:
    var start = perf_counter_ns()
    for _ in range(config.max_warmup_iters):
        keep(execute_once[regex, model](config.haystack))
        if perf_counter_ns() - start >= config.max_warmup_time:
            break

    var samples = List[Sample]()
    start = perf_counter_ns()
    for _ in range(config.max_iters):
        var sample_start = perf_counter_ns()
        var result = execute_once[regex, model](config.haystack)
        var elapsed = perf_counter_ns() - sample_start
        samples.append(Sample(Int(elapsed), result))
        if perf_counter_ns() - start >= config.max_time:
            break
    # Parsing, warmup, sample allocation, and CSV output are outside each sample.
    for sample in samples:
        print(String(sample.duration) + "," + String(sample.count))
