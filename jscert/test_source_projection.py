"""Mutation tests for the projection reader, run against a pinned checkout.

No input files are changed. Ill-sorted edits below operate on an in-memory
token copy after the source digest gate, so they exercise the reader too.
"""
from dataclasses import replace
import sys

if __package__:
    from . import source_language as sl, source_render
else:
    import source_language as sl
    import source_render


def change(clauses, module, name, before, after):
    d = sl.single(clauses, module, name)
    a, b = tuple(before.split()), tuple(after.split())
    offsets = [i for i in range(len(d.terms)) if d.terms[i:i+len(a)] == a]
    sl.require(len(offsets) == 1, "ambiguous mutation " + name + " " + before)
    i, = offsets
    target = replace(d, terms=d.terms[:i] + b + d.terms[i+len(a):])
    return [target if c is d else c for c in clauses]


FAIL = (
    ("JsSyntax", "value_prim", "prim > -> value", "bool > -> value"),
    ("JsSyntax", "prim", "prim_undef : prim", "prim_undef : value"),
    ("JsSyntax", "prim", "prim_null", "prim_undef"),
    ("JsNumber", "mult", "Fappli_IEEE.mode_NE", "Fappli_IEEE.mode_ZR"),
    ("JsNumber", "lt_bool", "-> bool", "-> number"),
    ("Shared", "int_of_char", "Ascii.ascii", "string"),
    ("Shared", "string_sub", "abs n", "neg n"),
    ("JsCommon", "type_of", "value_prim w", "value_prim v"),
    ("JsCommon", "type_of", "type_object", "type_of_prim w"),
    ("JsCommon", "type_of", "value_object _", "prim_null"),
    ("JsPreliminary", "strict_equality_test", "let ty2", "let ty1"),
    ("JsPreliminary", "convert_number_to_bool", "JsNumber.zero", "JsNumber.from_string"),
    ("JsPreliminary", "convert_number_to_bool", "JsNumber.nan", "unknown_constant"),
    ("JsPreliminary", "convert_prim_to_boolean", "convert_string_to_bool s", "convert_number_to_bool s"),
)


def check(root):
    clauses = sl.read(root)
    lang = sl.Language(clauses)
    for case in FAIL:
        modified = change(clauses, *case)
        try:
            sl.Language(modified)
        except ValueError:
            continue
        raise ValueError("unexpectedly accepted mutation " + str(case))

    # A type-correct replacement must reach both output languages.
    mutant = sl.Language(change(clauses, "JsPreliminary", "convert_number_to_bool",
                                "then false", "then true"))
    sl.require(source_render.Renderer(lang, False).lean() !=
               source_render.Renderer(mutant, False).lean(), "changed body lost in Lean")
    sl.require(source_render.Renderer(lang, True).coq_probes() !=
               source_render.Renderer(mutant, True).coq_probes(), "changed body lost in Coq")
    print("Source projection mutations", len(FAIL), "rejected and 1 traced to both outputs")


if __name__ == "__main__":
    check(sys.argv[1])
