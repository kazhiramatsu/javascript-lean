"""Regenerate the source projections and inventory their proof obligations.

The same source tree is printed into Lean and into Coq conversion goals.
Replaying this script alone proves neither set of goals. The Lean audit
and the optional build of JSourceCheck.v report separate results.
"""
from collections import Counter
import csv
from io import StringIO
from pathlib import Path
import sys

if __package__:
    from . import erase_audit, source_language as sl, source_places, source_render
else:
    import erase_audit
    import source_language as sl
    import source_places
    import source_render

HERE = Path(__file__).resolve().parent
NS = "JsProof.JSCert.Source."
MODULES = tuple("JSource" + m for m in (
    "Syntax", "Declared", "Places", "Locations", "Values", "Literals", "Truth",
    "Equality", "Conversions", "Order", "Integer", "Controls", "Native", "EqualRules"))
AUDIT = "JSourceAudit"
TABLES = {"source-correspondence.csv": 24, "source-constructors.csv": 101,
          "source-assumptions.csv": 69, "source-locations.csv": 82}

# Each theorem relates the actual projection to a concrete operation or
# to an existing semantic helper used by that operation. "Encoding" includes
# the injectivity requirement. "Bytes" are widened code units, never UTF-8.
BRIDGES = {
    "string_concat": ("concat", "Bytes"),
    "string_sub": ("substring", "Bytes and nonnegative offset and count"),
    "convert_literal_to_prim": ("literalConversion", "Encoding"),
    "convert_literal_to_value": ("literalValue", "Encoding"),
    "type_of_prim": ("primitiveType", "Encoding"),
    "type_of": ("typeOf", "Encoding"),
    "same_value": ("sameValue", "Constants"),
    "convert_number_to_bool": ("truthNumber", "Constants"),
    "convert_string_to_bool": ("truthBytes", "Bytes"),
    "convert_prim_to_boolean": ("truthPrim", "Constants"),
    "convert_value_to_boolean": ("truthValue", "Constants"),
    "convert_prim_to_number": ("toNumber", "Numerals and Reads on the operand"),
    "convert_number_to_integer": ("toInteger", "IntegerParts"),
    "convert_primitive_to_integer": ("primitiveInteger", "IntegerParts and Reads on the operand"),
    "convert_bool_to_string": ("booleanText", "Bool"),
    "convert_prim_to_string": ("toText", "Encoding and Writes on the operand"),
    "equality_test_for_same_type": ("tagAgreement", "Constants and both tags correct"),
    "strict_equality_test": ("strictValue", "Constants"),
    "inequality_test_number": ("numberLess", "Limits and FiniteLess"),
    "inequality_test_string": ("byteLess", "ByteOrder on Bytes"),
    "inequality_test_primitive": ("primitiveLess", "Limits, FiniteLess, ByteOrder and NeedsParser"),
    "typeof_prim": ("typeofPrim", "Encoding and clean state"),
    "string_of_propname": ("nameText", "Encoding and Writes on the property key"),
    "string_of_native_error": ("nativeInitialized", "Initial heap, native error prototype name"),
}


def key(symbol):
    return "Shared.int_of_char" if symbol == "int_of_char" else symbol


def helpers(language):
    deps = source_render.transitive(language)
    sl.require(set(deps) == set(BRIDGES), "missing source bridge")
    coes = Counter()
    for name, definition in language.defs.items():
        src = definition.src
        casts = [t.name for t in definition.body.walk() if t.implicit]
        coes.update(casts)
        theorem, boundary = BRIDGES[name]
        yield dict(module=src.module, helper=name, signature=" -> ".join(language.sigs[name]),
                   url=src.url, dependencies=" ".join(sorted(map(key, deps[name]))),
                   inserted_casts=" ".join(casts), projection=NS + name, lean=NS + theorem,
                   conditions=boundary, coq="ProjectionChecks.projected_" + name,
                   conversion="one unfolding" if src.kind == "Fixpoint" else "body")
    sl.require(coes == {"value_prim": 6, "prim_bool": 9}, "unexpected implicit coercions")


def constructors(language):
    for data in language.data:
        ty = data.src.name
        for ctor, sig in data.constructors.items():
            yield dict(inductive=ty, constructor=ctor, signature=" -> ".join(sig),
                       url=data.src.url, projection=NS + sl.DATA[ty] + "." + ctor,
                       coq="ProjectionChecks.ctor_" + ctor)


def assumptions(language):
    """Inventory source declarations within the twelve pinned .v files.

    This is a syntactic inventory, separate from Coq Print Assumptions.
    An implicit instance (e.g. number_comparable) is not a named field.
    """
    deps = source_render.transitive(language)
    declared = {key(s): s for s in language.externals}
    coes = set(language.casts.values())
    clauses = language.decls
    admitted = [c for c in clauses if c.kind == "Admitted"]
    instance = sl.single(clauses, "JsNumber", "number_comparable")
    sl.require(len(admitted) == 1 and admitted[0].module == instance.module and
               admitted[0].start == instance.stop + 1, "unexpected Coq admission")
    for d in clauses:
        if d.kind == "Admitted":
            continue
        classified = d.kind
        symbol = d.module + "." + d.name
        url = d.url
        if d == instance:
            classified = "Admitted instance"
            url = url.rsplit("-L", 1)[0] + "-L" + str(admitted[0].stop)
            scope = "Lean requires DecidableEq for abstract numbers"
        elif d.module == "JsNumber" and d.name in {"one", "add", "mult", "div"}:
            sl.require(d.kind == "Definition", "changed Flocq definition")
            classified = "Flocq definition"
            scope = "external to projection" if symbol in declared else "outside fragment"
        elif d.kind == "Coercion":
            scope = "constructor checked" if d.name in coes else "outside fragment"
        elif d.kind in ("Parameter", "Axiom"):
            scope = "external to projection" if symbol in declared else "outside fragment"
        else:
            continue
        local = declared.get(symbol)
        uses = [name for name, refs in deps.items() if local in refs]
        if classified == "Coercion" and d.name in coes:
            uses = [name for name, dec in language.defs.items()
                    if any(t.name == d.name and t.implicit for t in dec.body.walk())]
        if classified == "Coercion" and d.name in coes:
            coq = "ProjectionChecks.ctor_" + d.name
        elif local:
            coq = "ProjectionChecks.external_" + local.replace(".", "_")
        else:
            coq = ""
        field = local.split(".")[-1] if local and uses else ""
        yield dict(symbol=symbol, kind=classified, url=url, tokens=d.source,
                   scope=scope, coq_typecheck=coq, field=field, referenced_by=" ".join(uses))


def csv_text(rows):
    out = StringIO()
    writer = csv.DictWriter(out, rows[0].keys(), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return out.getvalue()


def proof_names():
    names = [name for mod in MODULES if mod not in {"JSourceSyntax", "JSourceDeclared"}
             for name in erase_audit.inventory(mod)]
    sl.require(len(set(names)) == len(names), "duplicate source theorem names")
    for t in ("witnessed", "orderedPrimitive", "castPrimitive", "signedZero", "payloadCollapse",
              "badParser", "badAlphabet", "mismatchedTag", "nullOverlap", "executingNull",
              "noDifferentType", "addressInjective", "allocationExtends"):
        sl.require(NS + t in names, "missing projection theorem " + t)
    return names


def audit_source(names):
    return ("import JSourceControls\nimport JSourceNative\nimport JSourceEqualRules\n\n" +
            "".join("#print axioms " + name + "\n" for name in names))


def generated(root):
    lang = sl.Language(sl.read(root))
    links = source_places.placements(lang, HERE)
    manifest = (dict(name=n, constructor=c, address=str(i),
                     heap="initialized" if present else "reserved only")
                for n, c, i, present in links)
    return {
        "JSourceSyntax.lean": source_render.syntax(lang),
        "JSourceDeclared.lean": source_render.Renderer(lang, False).lean(),
        "JSourceCheck.v": source_render.Renderer(lang, True).coq_probes(),
        "JSourcePlaces.lean": source_places.render(links),
        "source-correspondence.csv": csv_text(list(helpers(lang))),
        "source-constructors.csv": csv_text(list(constructors(lang))),
        "source-assumptions.csv": csv_text(list(assumptions(lang))),
        "source-locations.csv": csv_text(list(manifest)),
    }


def replay(root, write=False):
    files = generated(root)
    for file, src in files.items():
        target = HERE / file
        if write and (not target.is_file() or src.encode() != target.read_bytes()):
            target.write_bytes(src.encode())
        erase_audit.same(file, src)
    if write:
        (HERE / (AUDIT + ".lean")).write_bytes(audit_source(proof_names()).encode())
    return check()


def check(audit=None):
    """Registration hook after exact replay against the pinned external files."""
    names = proof_names()
    erase_audit.same(AUDIT + ".lean", audit_source(names))
    if audit is not None:
        actual = audit(AUDIT + ".log")
        sl.require(Counter(actual) == Counter(names), "unexpected source projection theorem inventory")
    ledgers = {}
    for file, size in TABLES.items():
        with (HERE / file).open(encoding="utf-8", newline="") as stream:
            rows = list(csv.DictReader(stream))
        sl.require(len(rows) == size, "bad row count " + file)
        ledgers[file] = rows
    links = ledgers["source-correspondence.csv"]
    sl.require({r["helper"]: (r["lean"],r["conditions"]) for r in links} ==
               {k: (NS+t,c) for k,(t,c) in BRIDGES.items()} and
               {r["lean"] for r in links} <= set(names), "incomplete source correspondence")
    counts = Counter(r["kind"] for r in ledgers["source-assumptions.csv"])
    sl.require(counts == {"Parameter":37, "Axiom":2, "Admitted instance":1, "Coercion":25,
                          "Flocq definition":4}, "incomplete source assumption inventory")
    sl.require(sum(bool(r["field"]) for r in ledgers["source-assumptions.csv"]) == 14,
               "missing external field")
    locations = ledgers["source-locations.csv"]
    sl.require([int(r["address"]) for r in locations] == list(range(82)) and
               [r["heap"] for r in locations] == ["initialized"] * 74 + ["reserved only"] * 8,
               "preallocation status differs")
    print(AUDIT, "public theorems", len(names), "projected helpers", len(links))
    return ledgers


def main(argv):
    if argv == ["modules"]:
        print(*MODULES, AUDIT, sep="\n")
    elif len(argv) == 1 or (len(argv) == 2 and argv[1] in ("--check","--write")):
        replay(argv[0], write=argv[1:] == ["--write"])
    else:
        raise ValueError("expected modules or JS_ROOT [--check|--write]")


if __name__ == "__main__":
    main(sys.argv[1:])
