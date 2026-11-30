"""Run the moregex runtime tests in one process."""

from test.runner import TestRunner, module_selected

import test.test_ast_foundations as test_ast_foundations
import test.test_capabilities as test_capabilities
import test.test_delimited as test_delimited
import test.test_email as test_email
import test.test_fallback as test_fallback
import test.test_find as test_find
import test.test_literals as test_literals
import test.test_nfa as test_nfa
import test.test_public_api as test_public_api
import test.test_result_foundations as test_result_foundations
import test.test_simd_equivalence as test_simd_equivalence
import test.test_syntax as test_syntax
import test.test_unicode as test_unicode
import test.test_large as test_large
import test.test_sets as test_sets
import test.test_capture_prefilter as test_capture_prefilter
import test.test_unicode_runs as test_unicode_runs
import test.test_trie_tables as test_trie_tables
import test.test_dfa as test_dfa
import test.test_literal_filter as test_literal_filter
import test.test_finite_prefix as test_finite_prefix
import test.test_features as test_features
import test.test_ascii_dfa as test_ascii_dfa


def main() raises:
    var tests = TestRunner()
    comptime if module_selected["test_ast_foundations"]():
        tests.run(
            "test/test_ast_foundations.mojo",
            test_ast_foundations.run_tests[True],
        )
    comptime if module_selected["test_capabilities"]():
        tests.run(
            "test/test_capabilities.mojo", test_capabilities.run_tests[True]
        )
    comptime if module_selected["test_email"]():
        tests.run("test/test_email.mojo", test_email.run_tests[True])
    comptime if module_selected["test_delimited"]():
        tests.run("test/test_delimited.mojo", test_delimited.run_tests[True])
    comptime if module_selected["test_fallback"]():
        tests.run("test/test_fallback.mojo", test_fallback.run_tests[True])
    comptime if module_selected["test_find"]():
        tests.run("test/test_find.mojo", test_find.run_tests[True])
    comptime if module_selected["test_literals"]():
        tests.run("test/test_literals.mojo", test_literals.run_tests[True])
    comptime if module_selected["test_nfa"]():
        tests.run("test/test_nfa.mojo", test_nfa.run_tests[True])
    comptime if module_selected["test_public_api"]():
        tests.run("test/test_public_api.mojo", test_public_api.run_tests[True])
    comptime if module_selected["test_result_foundations"]():
        tests.run(
            "test/test_result_foundations.mojo",
            test_result_foundations.run_tests[True],
        )
    comptime if module_selected["test_simd_equivalence"]():
        tests.run(
            "test/test_simd_equivalence.mojo",
            test_simd_equivalence.run_tests[True],
        )
    comptime if module_selected["test_syntax"]():
        tests.run("test/test_syntax.mojo", test_syntax.run_tests[True])
    comptime if module_selected["test_unicode"]():
        tests.run("test/test_unicode.mojo", test_unicode.run_tests[True])
    comptime if module_selected["test_large"]():
        tests.run("test/test_large.mojo", test_large.run_tests[True])
    comptime if module_selected["test_sets"]():
        tests.run("test/test_sets.mojo", test_sets.run_tests[True])
    comptime if module_selected["test_capture_prefilter"]():
        tests.run(
            "test/test_capture_prefilter.mojo",
            test_capture_prefilter.run_tests[True],
        )
    comptime if module_selected["test_unicode_runs"]():
        tests.run(
            "test/test_unicode_runs.mojo", test_unicode_runs.run_tests[True]
        )
    comptime if module_selected["test_trie_tables"]():
        tests.run(
            "test/test_trie_tables.mojo", test_trie_tables.run_tests[True]
        )
    comptime if module_selected["test_dfa"]():
        tests.run("test/test_dfa.mojo", test_dfa.run_tests[True])
    comptime if module_selected["test_literal_filter"]():
        tests.run(
            "test/test_literal_filter.mojo", test_literal_filter.run_tests[True]
        )
    comptime if module_selected["test_finite_prefix"]():
        tests.run(
            "test/test_finite_prefix.mojo", test_finite_prefix.run_tests[True]
        )

    comptime if module_selected["test_features"]():
        tests.run("test/test_features.mojo", test_features.run_tests[True])
    comptime if module_selected["test_ascii_dfa"]():
        tests.run("test/test_ascii_dfa.mojo", test_ascii_dfa.run_tests[True])
    tests^.finish()
