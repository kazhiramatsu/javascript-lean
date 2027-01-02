# Assumptions and branch risks in the JSCert rules

## Scope and reproduction

The baseline is [JSCert 891828c1, JsPrettyRules.v](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v).
Line numbers marked **R** refer to that file. **I** refers to
[JsInterpreter.v](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v)
and **C** to [JsCorrectness.v](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v).
The interpreter's choice of a rule in a correctness proof only justifies
that direction of use. The relational rule can allow more outcomes.

From the directory containing this file, run the following local audit.

```sh
python3 -B - <<'PY'
from audit_risks import inspect_rules
from collections import Counter
rows = inspect_rules()
print(len(rows), Counter(r['risk_status'] for r in rows.values()))
for name, r in rows.items():
    if r['risk_status'] in ('defect', 'empty'):
        print(name, r['risk_flags'], r['risk_evidence'])
PY
```

The script reads both original pairs `JRules/JIntro` and `JTyped/JTIntro`,
plus `rules.csv`, `review.csv`, `typed-rules.csv` and `totality.csv`. It
imports neither generator. It checks unique coverage and reconstructs
the exact theorem header, guard hypotheses, child derivations, goal and
proof arguments from each constructor. It checks the order of child
judgments against the premise order in the table. Side conditions and
child judgments appear separately in Lean. The source table supplies
their interleaving. A mismatch raises an exception. Cross-checking the
table against Coq is a separate task. The cases below include hand
checks of the indicated source, interpreter and helper definitions.

The returned dictionary is keyed by constructor. It supplies four
columns of the original-rule audit.

| Field | Interpretation |
|---|---|
| `assumption_check` | Both introduction statements and proofs match their respective constructors. Counts exclude the outer binders. |
| `risk_flags` | Semicolon-delimited local observations. A case name refers to a section below. |
| `risk_status` | `defect` identifies a rule implicated in a demonstrated guard or result defect. `empty` denotes an intentionally empty predicate. `review` records a manual check with conditions. `screened` means that the syntactic pass has no further case note. |
| `risk_evidence` | Declaration lines in JIntro and JTIntro, implicated variables or guard numbers and a case link. |

The 938 rows comprise 886 screened rows, 34 defect cases, 16 reviewed
cases and two intentionally empty predicates. Each of the 34 defect cases has a
separate execution repair. R695 is a correct competing rule under
review. The 938 conclusions are conditional introductions. The scan sees **no**
literal child equal to its parent judgment, directly opposed guards, or
self-disequality. This is a bounded syntactic check. It does not solve
arbitrary logical constraints, establish inhabitation, reconstruct Coq
elaboration, or prove equivalence to Coq. In particular a binder seen
inside a guard can still be underconstrained.

* The scan tracks the input variables of each judgment, then guard
  variables and child answers in premise order. It checks whether a
  child input uses a fresh variable, whether a result variable occurs
  only in the answer and whether the final child answer is the parent
  answer. For all 308 two-child constructors the first answer variable
  occurs in the second input. This does not prove semantic state
  preservation. See [state](#state), [properties-result](#properties-result)
  and [conversion](#conversion).
* `negative` marks 124 guarded constructors using Lean negation or
  disequality. Of these, 37 include a helper requiring extra shape
  premises in the *same guard*. The check intentionally includes sibling
  conjuncts. Such a flag alone gives no evidence of a reachable fault.
  A shape premise is a sufficient condition in `totality.csv`.
  `holds x` means `x.val = yes`. A failed computation can make that
  equality false, and its negation true. A check of the final judgment
  alone misses faults in discarded computations. See [caller](#caller).
* The scan flags quantified guards, syntactic rebinding, unused binders
  and variables used once in a disequality guard. It detects both
  problematic single-witness exclusions below. It does not interpret
  every negative condition as a universal quantifier.

`JTyped` preserves the baseline statements considered here.
`JExecution` is a separate relation. The repaired branches below are
intentional distinctions from the extract. The checks refer to the
particular input stage, so an old local derivation does not imply a path
from a complete source program. The symbols S and T denote heaps with
their environments and allocation counters. We hold the context fixed.

## Accessor and equality premises

* **accessor-result (923, 936)**. An internal continuation accepts a
  primitive in place of the created function. The resulting invalid
  descriptor can collapse the next command into the same fault marker
  for unrelated locations. `FaultCollision.observed` reaches an unallocated
  pointer from a clean intermediate input. The execution rule now requires
  an object identity before constructing the descriptor. Allocation,
  callability and reachability from source are separate obligations.
* **equality-type (1400)**. The different-type branch also accepts
  identical types. In particular, the original relation permits both
  Boolean answers for abstract equality of null with itself. Require
  different types before taking this branch, as in the interpreter.

## Outcome and control defects

### string-wrapper

**R4461–4472.** The five tests on the proposed object leave its own
properties and unrelated internal slots unconstrained. An object with a
pre-existing extra property can pass them all. I1055–1064 creates a
fresh object, installs the string method and sets the primitive value
before allocation. The added `canonicalStringBox` guard enforces equality
to this whole object. `JStringBoxGuard.lean` proves that both slot writes
receive objects of the required shape and that the result is safe when the
input string is safe. The corresponding Coq proof sketch (C2665–2682)
ends in an admission at the end of the enclosing lemma.

### boolean-result

**R4542–4545.** Set the receiver to primitive true, b to true, s to
`"true"` and the argument list to empty. `JsCommon.v:1205–1211`
permits the primitive view. `JStore.lean` implements that equality and
`JNumbers.lean` implements the conversion. The two guards contain no
occurrence of o and the rule has no children. Substituting normal true
or normal false for o leaves both premises unchanged. The repaired
result is normal **string** `"true"` in S. Compare I2747 and C5259.

### properties-result

**R3520–3523.** The conversion produces y. Step 5 produces o1. The
parent concludes an unrelated o. Given any successful pair of child
proofs, keep them both and change o to a throw. This is a conditional
substitution argument. The fix uses one answer for the final child and
parent. Separately, the typed port carries
a partial descriptor through steps 5 and 6. See `ObjectDefineProperties.lean`
and its `DefinesMany.success` and `DefinesMany.deterministic` for the
existing ordinary-object model.

### array-class

**R4216 and R4220.** For class `"Array"` the first leaf yields true and
the second yields false unconditionally. The false leaf needs the
complement of the first test. I2816–2824 takes exactly this branch.
A class string is an internal ES5 observation. The modern IsArray
operation also deals with proxies.

### finally

**R124, R690–698, R722–729.** With a throw and no catch,
`JsPrettyInterm.v:1636–1640` does not intercept the first try result.
Generic propagation can ignore a finally block whose own throw would
replace the first. For example, use `try { throw true; } finally { throw false; }`.
The execution route excludes early propagation through `stat_try_1`
for terminating completions and lets that continuation select the next
step. R695 forwards the throw to the correct finalization rule. This also matters to break, return and continue. Compare the
existing `Test262TryFinally` profile.

### eval

**R3291 and R3296.** The old request fixes the direct-call flag and the
context, yet b can be chosen independently. In the parse table give the
same nontrivial string, e.g. `with ({}) {}`, a non-strict AST and a
strict syntax error. Either guard is available with its own choice of b.
I1969 selects direct AND strict-context. The execution guards now use
`validEvalFlag`, whose uniqueness and exclusion lemmas are in
`JRouting.lean`. An unregistered parse remains distinct from a known
syntax error. Accuracy of a supplied AST is an external obligation.

## Execution guards and state

The following changes are implemented in `guard_repairs.py` and
`JGuardFacts.lean`. The preserved constructors still explain exactly
what the problematic derivations assume. References to the standard use
[ES5.1](https://262.ecma-international.org/5.1/), the edition relevant
to the port.

### state

**R2831.** At `spec_binding_inst_8` take a program with no variable
declarations. The old child may start in an arbitrary T and return
`out_void T`, even though its parent starts in S. The repair passes S.
Compare I1293–1318 and C3024.

**R4268 and R4274.** Take `join` at length zero with an undefined
separator or a string separator. Both child calls previously used an
unrelated T. Conversion of the comma or a string can therefore return
in T and the next stage produces `""` in T. The repair starts the
conversion and its continuation in S. The continuation's request still
carries the conversion result, including its post-state. No conversion
is skipped at length zero. See I2839–2851 and C5639–5646.

### discarded-completion

**R428, R880, R4341, R4364, R4369, R4413 and R4422.** Each input
contains `out_ter S R` for an unrestricted result R. Finite termination
can carry a throw. For example, apply `push` with no arguments to an
object with a non-writable length of zero. When the strict length
write throws, R4422 can return zero in the post-write state. The
expression abort rule can also return the exception. The same omission
can start the next iteration after a failed element write (R4413),
return a value after a failed length write (R4341 and R4369), perform a
length write after failed deletion (R4364) or return the literal after
a failed length adjustment (R880). The last example describes a
continuation input. Reachability from ordinary array syntax requires
a separate argument.

JSRef tests for throws at I1844, I2432, I2436, I2859 and I2864–2865.
Its `if_not_throw` in `JsInterpreterMonads.v` L235–240 forwards throws
and otherwise assumes the child can only finish normally. R428 has a
second source of evidence. A throwing variable initializer must skip
the entire loop. I2277 uses `if_ter`, which also accepts a throw
(`JsInterpreterMonads.v` L199–204). The execution rules require
`normalCompletion` at all seven continuations. This rules out all
abrupt result tags, including invalid inputs to the internal stages.
The statement and expression abort routes retain the child state.

### switch

**R526, R534 and R539.** Take no remaining clauses, empty accumulated
value and `R = break label`. The old normal rule can proceed to the
empty tail, yielding normal completion. The abrupt rule preserves the
break. The normal route now requires `restype_normal`. Throws use
ordinary abort propagation. Compare I2098–2104, C3658–3667 and
[§12.11](https://262.ecma-international.org/5.1/#sec-12.11).

### generic

**R2010 and R2015.** An enumerable-only update to a configurable data
property is generic. It also satisfies the old change test because
`isData(old) ≠ isData(delta)`. Step 6a could discard the old value.
The repaired guard requires a well-formed delta with the opposite
property kind. `Fields.merge` in `ObjectDescriptor.lean` preserves the
old value for a generic delta. I430, C1664 and
[§8.12.9](https://262.ecma-international.org/5.1/#sec-8.12.9) distinguish
generic updates before a kind change.

### shrink

**R2202, R2208 and R2214.** Take old length 3, new length 3 and an
unchanged, non-writable length descriptor. Ordinary definition can
succeed. Step 3g also allowed rejection. When writable, a non-shrinking
update could enter the deletion route. Both 3g clauses now require
new length < old length. The rejecting branch checks an explicit
false writable flag. I543–547 and C1711–1713 enforce this control
order. See [§15.4.5.1](https://262.ecma-international.org/5.1/#sec-15.4.5.1).

### signed-zero

**R2189, R2195, R4185 and R4194.** Use `Array(-0)` or set an array
length to negative zero. ToUint32 yields zero. The typed port compared
the resulting positive zero and the input with structural equality.
The old rules could select RangeError. The new guards compare the two
numeric values via `Number.strictEqual` and reject malformed Uint32
answers. In particular, a fractional input, infinity or NaN cannot
match a Uint32. The length update retains the original two conversions
and their order, since a value object may produce effects twice.
`JsNumber.v:17–19` declares abstract constants, so the equality tests at
I539 and I1044 alone do not establish the same behavior for abstract
Coq numbers. See [§15.4.2.2](https://262.ecma-international.org/5.1/#sec-15.4.2.2)
and [§15.4.5.1](https://262.ecma-international.org/5.1/#sec-15.4.5.1).

### object-create

**R3433 and R3439.** With prototype true the TypeError route applies,
but the allocating route had no premise. In `JStore.lean`,
`object_set_proto` can turn an invalid primitive into an absent
prototype. A second problem appears on malformed intermediate data.
A fault in type_of compares unequal to *both* tags in R3433. The two
guards now accept an object reference or null for
allocation and the other ES5 primitives for rejection. A fault cannot
select either route. Compare `ObjectCreate.lean` and the
`Test262ObjectCreate` profile with
[§15.2.3.5](https://262.ecma-international.org/5.1/#sec-15.2.3.5).

### apply

**R3974 and R3982.** Take `argArray = object 0` and witness `array = 1`.
The old disequality holds, yet the receiver of the length lookup is an
object. A primitive boolean, number or string is sufficient for the
TypeError route. Null and undefined take the empty-arguments route,
objects take the lookup route. Compare I2886–2896 and C5207 with
[§15.3.4.3](https://262.ecma-international.org/5.1/#sec-15.3.4.3).
The shared `ObjectApplyArguments.lean` model uses the modern length
conversion. The agreement claimed here concerns the early type test.

### array-item

**R4173 and R4179.** Take numeric 0 and witness 1. The old guard accepts
the argument as a stored item when both property writes succeed. The
array should have length zero with no item. The repair tests the actual
argument and removes the witness. The single non-number branch agrees
with the shared `ObjectArrayCreate.lean` constructor on its domain.
Compare I1039–1050, C2623 and
[§15.4.2.2](https://262.ecma-international.org/5.1/#sec-15.4.2.2).

## Empty and conditional premises

### empty

**R4771 and R4775.** Both rules have a free answer but require
`implementation_prealloc B`. This inductive predicate has zero
constructors in [JsPrettyInterm.v:1752–1758](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyInterm.v#L1752-L1758).
The concrete helper in `JControl.lean:59` returns no. Even a bad input
would produce a fault in `JConcrete.op`, which cannot satisfy `holds`.
These introductions remain vacuous in the pinned setting. An extension
adding any such preallocation must specify the answer as well. The
untyped model parameter is free to supply a different interpretation.

### rebind

**R2170–2173.** The outer binder list contains o twice. The generated
clause uses one binder for the visible occurrences. In contrast,
**R4530 and R4590** bind O outside a let that introduces a new O. The
outer O is unused, and the allocation uses the updated wrapper. These
are syntactic scope observations. They leave the original Coq
elaboration unchecked.
The other unused Lean arguments at R845, R2297 and R5306 do not supply
any result or heap. Such binders still require an inhabitant at use
sites. There is no corresponding computed effect to remove.

### conversion

**R4838–4845.** The first child applies K in the state embedded in
`ret S v`. The next judgment uses S0 as its outer index but carries the
first answer o1. For a normal `out_ter T w` the continuation returns
`vret T w`. An abnormal reply uses generic propagation. This is the
only two-child clause with syntactically different outer child states.
Conflating this case with the three unbound child states would incorrectly
discard the post-conversion heap.

### string-index

**R5104, R5108.** The rules use a signed 32-bit intermediate at
R5076–5110. The old in-bounds guard accepts a negative index when the
string length is positive. The Lean helper converts a negative argument
to zero before dropping code units. The Coq helper takes its absolute
value. Even a nonnegative property name can wrap during the preceding
conversion. Both execution leaves now check the supplied length and
the range 0 through 2,147,483,647 before comparing the index to the
length. This rejects unsupported cases and leaves full canonical index
recognition as a separate obligation.

### caller

**R3881–3893.** The first child performs a default get. Both guarded
continuations inspect the state in its result, including any getter
effects. [JsCommon.v:681–685](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCommon.v#L681-L685)
tests key `"caller"`, an object result, its code slot and the strict bit
of that code. Compare I193 with `callerCode` and `callerStrict` in `JStore.lean`. On a well-formed
strict function result these guards are complementary. The strictness check inspects the returned function. The receiver
may have a different strictness.

A clean object identifier alone need not designate an allocated object.
For a missing reference such as 65536 in the initial state,
`getObj` returns a fault and `slot` also returns a fault. The tag of
that result is not `"Some"`. The boolean check returns no and the
negated normal guard can pass. This is a failure of an unrestricted
claim that clean terms guarantee all intermediate lookups. It requires a
heap-domain invariant or a checked lookup where a reference is required.
It does not demonstrate a source expression producing a dangling object.
The updated helper checks the object tag before looking up a code slot.
`JSiteCallerExamples.lean` covers a primitive in the initial heap and
`JSiteCaller.lean` records the old helper separately.

### accessor

**R3060–3070.** The strict arguments rule fixes vthrower by the first
equality to the thrower preallocation. The second equality constructs
the getter and setter with that very value and both flags false. The
first child defines caller and the next continuation defines callee in
the state embedded in the first result. Compare I1275. **R3122 and
R3129** install caller and arguments on a strict function. **R4052 and
R4059** do so on a bound function. **R3017** instead uses two distinct
object references and a configurable accessor on the parameter map.
Keeping the callee and arguments keys distinct matters.

`T.acc?` accepts undefined or a reference. Its success alone cannot
establish that the heap contains the reference or that it is callable.
`JInitial.lean:82–97,172` supplies the preallocation in the initial
heap. A proof for later states requires preservation. The original
negative controls `JsProof.JSCert.Typed.Total.invalidAccessor`
(`JBoundary.lean:69`) and `unrestricted_false` (`JUse.lean:28`) use
a boolean getter and setter. They concern the unchecked helper at its
declared input type. They do not contradict the equalities of R3060.

## Lean evidence

[Discard.reference and Discard.type_error](JSourceDiscardWitness.lean)
exhibit two competing answers at R4422. The [seven continuation
proofs](source-discard.md) cover R428, R880, R4341, R4364, R4369,
R4413 and R4422 and preserve the complete abrupt receipt.

The following are declarations in `JsProof.JSCert.Typed.Execution.GuardTests`.
The comparisons refer to the pinned rule and the corresponding execution
guard for its specific input stage.

| Case | Witness for the old rule or its premises | Execution evidence |
|---|---|---|
| R2831 | `no_vars`, `old_binding` | `binding` |
| R4268, R4274 | `old_join` | `join_default`, `join_separator` |
| R534 | `old_switch_two_answers` | `normal_excludes_break`, `switch_preserves_break`, `switch_preserves_normal` |
| R2015 | `generic_update` | `Guard.generic_preserves_kind` in the parent namespace |
| R2208, R2214 | `shrink_controls` | `shrink_guard` |
| R2189, R2195, R4185, R4194 | `length_controls` | `lengths_agree`, `converted_index`, `converted_guard`, `numeric_length_agrees` |
| R3433, R3439 | `rejected_fault`, `object_create` | `Guard.prototype_iff` in the parent namespace |
| R3974 | `apply_disequality_allows_object` | `branch_controls`, `bad_list_agrees` |
| R4173 | `array_disequality_allows_number` | `branch_controls`, `single_item_agrees` |
| R3886, R3891 | `caller_hidden_lookup` | `caller_controls` for the underlying heap operation |

`lengths_agree` concerns every binary64 input and a previously computed
Uint32 candidate. `converted_guard` uses the single numeric argument
itself to compute that candidate. In a length update the two conversions
can involve user code. The first theorem applies after those conversions.
The second one requires the numbers to coincide. The heap samples for
`caller_controls` and `caller_hidden_lookup` test the result guard in
isolation. They do not assert reachability of these heaps.

## Limits of this audit

These are local tests and directed repairs. The data-flow pass uses
variable occurrence, so it cannot detect all heap aliasing or a wrong
effect computed by a helper. It also cannot infer which constructors
are reachable from the initial heap. Proving that every intermediate
operation is fault-free, covering arbitrary side-condition logic and
establishing determinism or semantics preservation for all five
judgments require separate arguments. In particular, a model using
`Derives` alone has no well-formed state hypothesis. The 938-row
dictionary does not change those proof obligations.
