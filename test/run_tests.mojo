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
        tests.run_functions[test_ast_foundations.TEST_FUNCTIONS](
            "test/test_ast_foundations.mojo"
        )
    comptime if module_selected["test_capabilities"]():
        tests.run_functions[test_capabilities.TEST_FUNCTIONS](
            "test/test_capabilities.mojo"
        )
    comptime if module_selected["test_email"]():
        tests.run_functions[test_email.TEST_FUNCTIONS]("test/test_email.mojo")
    comptime if module_selected["test_delimited"]():
        tests.run_functions[test_delimited.TEST_FUNCTIONS](
            "test/test_delimited.mojo"
        )
    comptime if module_selected["test_fallback"]():
        tests.run_functions[test_fallback.TEST_FUNCTIONS](
            "test/test_fallback.mojo"
        )
    comptime if module_selected["test_find"]():
        tests.run_functions[test_find.TEST_FUNCTIONS]("test/test_find.mojo")
    comptime if module_selected["test_literals"]():
        tests.run_functions[test_literals.TEST_FUNCTIONS](
            "test/test_literals.mojo"
        )
    comptime if module_selected["test_nfa"]():
        tests.run_functions[test_nfa.TEST_FUNCTIONS]("test/test_nfa.mojo")
    comptime if module_selected["test_public_api"]():
        tests.run_functions[test_public_api.TEST_FUNCTIONS](
            "test/test_public_api.mojo"
        )
    comptime if module_selected["test_result_foundations"]():
        tests.run_functions[test_result_foundations.TEST_FUNCTIONS](
            "test/test_result_foundations.mojo"
        )
    comptime if module_selected["test_simd_equivalence"]():
        tests.run_functions[test_simd_equivalence.TEST_FUNCTIONS](
            "test/test_simd_equivalence.mojo"
        )
    comptime if module_selected["test_syntax"]():
        tests.run_functions[test_syntax.TEST_FUNCTIONS]("test/test_syntax.mojo")
    comptime if module_selected["test_unicode"]():
        tests.run_functions[test_unicode.TEST_FUNCTIONS](
            "test/test_unicode.mojo"
        )
    comptime if module_selected["test_large"]():
        tests.run_functions[test_large.TEST_FUNCTIONS]("test/test_large.mojo")
    comptime if module_selected["test_sets"]():
        tests.run_functions[test_sets.TEST_FUNCTIONS]("test/test_sets.mojo")
    comptime if module_selected["test_capture_prefilter"]():
        tests.run_functions[test_capture_prefilter.TEST_FUNCTIONS](
            "test/test_capture_prefilter.mojo"
        )
    comptime if module_selected["test_unicode_runs"]():
        tests.run_functions[test_unicode_runs.TEST_FUNCTIONS](
            "test/test_unicode_runs.mojo"
        )
    comptime if module_selected["test_trie_tables"]():
        tests.run_functions[test_trie_tables.TEST_FUNCTIONS](
            "test/test_trie_tables.mojo"
        )
    comptime if module_selected["test_dfa"]():
        tests.run_functions[test_dfa.TEST_FUNCTIONS]("test/test_dfa.mojo")
    comptime if module_selected["test_literal_filter"]():
        tests.run_functions[test_literal_filter.TEST_FUNCTIONS](
            "test/test_literal_filter.mojo"
        )
    comptime if module_selected["test_finite_prefix"]():
        tests.run_functions[test_finite_prefix.TEST_FUNCTIONS](
            "test/test_finite_prefix.mojo"
        )

    comptime if module_selected["test_features"]():
        tests.run_functions[test_features.TEST_FUNCTIONS](
            "test/test_features.mojo"
        )
    comptime if module_selected["test_ascii_dfa"]():
        tests.run_functions[test_ascii_dfa.TEST_FUNCTIONS](
            "test/test_ascii_dfa.mojo"
        )
    tests^.finish()
