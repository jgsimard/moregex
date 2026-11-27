"""Reject a program budget overflow before expanding a billion repeats."""
from moregex import Regex

comptime UNSUPPORTED = Regex("(a|aa){1000000000}suffix")


def main():
    print(UNSUPPORTED.root)
