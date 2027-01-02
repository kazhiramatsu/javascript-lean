# Inherited reads and dependent continuations

A read has three possible stages. The wrapper may supply an own value, the
first matching prototype may supply a value, or the walk can reach null.
The last case gives a normal `undefined`. Failure to derive any result is
a separate observation.

## From a path to an execution

[Layer](JSourceGetOnlyLayer.lean) checks the actual object at a location,
the two lookup method tags, and the own table or the result of the signed
string index algorithm. A [Path](JSourceGetOnlyPath.lean) ends at the first
hit or a null parent. Each link requires a miss and the actual prototype
slot. There is no global depth bound. An infinite walk without a hit
cannot supply such a finite path.

The pinned [JsPrettyRules.v](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L5198-L5231)
performs a default own lookup, branches on the descriptor and only then
selects a prototype. [Path.produce](JSourceGetOnlyBuild.lean) constructs
the typed and guarded GetProperty derivations. [Path.forced](JSourceGetOnlyPath.lean)
inverts every guarded derivation, including the alternatives for an
inconsistent tag or a spurious prototype hop. The
[final Get](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1754-L1773)
needs the default Get tag and a data descriptor or absence.
[Path.iff](JSourceGetOnlyResult.lean) then fixes the entire guarded
outcome to a normal value in the original state. The original typed
relation has an existence witness. No uniqueness is claimed for it.

## String wrapper in the initial realm

The two prototype records come from the initial heap. The
[heap proof](JSourceInheritedRealm.lean) checks their slots using the
pinned initialization proofs. All of their properties contain object
references. This also rules out accidentally recovering a missed string
character from a prototype.

| Key on a freshly boxed string | Selected object | Explanation |
| --- | --- | --- |
| `toString` | 71 | The string prototype shadows object 65 on the next level |
| `valueOf` | 72 | The string prototype supplies the function |
| `hasOwnProperty` | 62 | The string prototype misses and the object prototype hits |
| `missingName` | no object | The null tail returns `undefined` |

The [controls](JSourceInheritedNames.lean) quantify over the boxed text
and execution context. [mask and reveal](JSourceInheritedEdit.lean) check
the exact successor state of the internal table write and erase
primitives. A surface assignment or delete still needs the corresponding
permission check.

The [original string rule](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L5067-L5114)
converts an index through a signed integer. On an ordinary own miss,
the key `"2147483648"` has no guarded result. Above that boundary a
present character is lost. [legacy_iff](JSourceInheritedOriginal.lean)
keeps both outcomes. [run_iff](JSourceInheritedRun.lean) instead uses
the corrected string own rule followed by the actual property and Get
continuations. Every valid key on a `StringGet.Heap` has a unique normal
result there. [agreement](JSourceInheritedAgreement.lean) proves that
the three derivations can share an output exactly when

* the ordinary own table supplies a descriptor, or
* the key differs from `"2147483648"` and every in-bounds character
  index with this canonical spelling is below 2147483648.

The bound on the wrapped text remains `Arrays.maxLength` in both models.

## Test262 comparison

The pinned `BoxedBrand` realm used by the `StringExotic` profile has a
smaller set of built-ins. [Renaming](JSourceInheritedRenaming.lean)
exchanges 12 with 71 and 13 with 72. These are identities of the two
returned methods only. The comparison says nothing about applying those
functions. [paired_iff](JSourceInheritedTest262.lean) characterizes
agreement on all strings and valid keys. An own hit always agrees.
On a miss exactly four keys disagree.

* `constructor`
* `hasOwnProperty`
* `isPrototypeOf`
* `propertyIsEnumerable`

[Get inversion](JSourceInheritedSearch.lean) covers arbitrary receivers,
call implementations and outcomes in the smaller realm. Both reads
preserve their respective heaps. The comparison uses the profile's
three-level search. It does not change the pinned Test262 model.

## Composing reads

An [Inherited.Plan](JSourceInheritedPlan.lean) returns a result or reads
a valid UTF-16 key and chooses a continuation using the value. The plans
are well-founded and read-only after the optional setup write.
`Steps.bind_iff` equates sequential execution to concatenation of the
two traces. [trace_iff](JSourceInheritedSteps.lean) requires agreement
only on keys actually visited. [compare_iff](JSourceInheritedCompare.lean)
equates an executable comparison with the wrapper entry, frame and
both derivations on the same trace. The result type can be arbitrary.
The comparison does not ask for decidable equality on that type.

[Examples](JSourceInheritedExamples.lean) select `valueOf` after reading
`toString`. An untaken branch would disagree. Another plan reads
`hasOwnProperty` and discards the result. Both programs in the latter
comparison return `undefined`, but their traces differ and the checker
rejects a common receipt.

These are Lean plans over the existing setup grammar. Source parsing,
accessor calls, proxy traps and mutation during a read need separate
rules. This comparison adds no Test262 file passes.
`source_inherited.py` registers 86 theorems for the independent kernel
audit. The generalized final Get inversion adds three declarations to
the [prior audit](source-get-only.md).
