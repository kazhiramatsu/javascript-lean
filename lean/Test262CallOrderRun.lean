import Test262CallOrderRules

/-!
Each body executes precisely after argument evaluation using the common Dispatched relation. The caught exception must pass an actual inherited instanceof check or the two string predicates. A normal spread result requires the final done record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallOrder
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action dispatch single collect Collected)
open RelationOrder (Store State bind num)
open GeneratorMeta (unpack repack ascii)

structure Invocation where
  body : Body
  initial : Store
  args : List (Argument State)

def plan (strict : Bool) : Program → Invocation
  | .assign n => ⟨.blank,start .blank strict,left n⟩
  | .unbound n => ⟨.blank,start .blank strict,right n⟩
  | .sum n _ => ⟨.third,start .third strict,addition n⟩
  | .throws x y _ _ => ⟨.blank,functions strict x y,[call "x",call "y"]⟩
  | .spread => ⟨.emptySpread,start .emptySpread strict,[spread]⟩

def expect (out : Outcome State V) (want : V) :=
  match out with
  | (.normal v,h) => if v = want then some h else none
  | _ => none

def catchAs (out : Outcome State V) (c : RelationOrder.Caught) : Option Store := do
  let (v,t) ← CallInvalid.caught out
  RelationOrder.handler v t c

def finishAs (out : Outcome State V) : Program → Option Store
  | .assign _ | .spread => expect out .undef
  | .sum _ n => expect out (num n)
  | .throws _ _ other wanted => catchAs out (.string other wanted)
  | .unbound _ => catchAs out (.error "ReferenceError")

def run (strict : Bool) (p : Program) : Option Store := do
  let r := plan strict p
  let out ← invoke r.body r.initial r.args
  finishAs out p

def Runs (strict : Bool) (p : Program) (t : Store) :=
  let r := plan strict p
  ∃ out, Objects.CallSequence.Dispatched (ops r.body) r.initial (target r.body) r.args out ∧
    finishAs out p = some t

theorem run_iff {strict p t} : run strict p = some t ↔ Runs strict p t := by
  constructor
  · intro ok
    obtain ⟨out,done,ok⟩ := unpack ok
    exact ⟨out,Objects.CallSequence.dispatch_iff.mp done,ok⟩
  · rintro ⟨out,ran,ok⟩
    exact repack (Objects.CallSequence.dispatch_iff.mpr ran) ok

theorem unbound {strict n t} (ok : Runs strict (.unbound n) t) :
    let h := start .blank strict
    RelationOrder.lookup (RelationOrder.throwing h 17).2 "x" = none ∧
      RelationOrder.instanceOps.Applied (RelationOrder.throwing h 17).2
        (.object h.nodes.length) (.object 8) (.normal true,t) := by
  obtain ⟨out,done,post⟩ := ok
  have ran := Objects.CallSequence.dispatch_iff.mpr done
  change invoke .blank (start .blank strict) (reads::[writes n]) = some out at ran
  have bad := firstMissing strict [writes n]
  rw [bad.1] at ran
  cases ran
  refine ⟨bad.2,?_⟩
  change RelationOrder.handler (.object (start .blank strict).nodes.length)
    (RelationOrder.throwing (start .blank strict) 17).2 (.error "ReferenceError") = some t at post
  obtain ⟨i,name,matching⟩ := CallInvalid.handler.mp post
  have eq : some 8 = some i := name
  cases eq
  exact matching

theorem firstOnly {strict x y other wanted t} (ok : Runs strict (.throws x y other wanted) t) :
    t = functions strict x y ∧ text x ≠ text other ∧ text x = text wanted := by
  obtain ⟨out,done,post⟩ := ok
  have ran := Objects.CallSequence.dispatch_iff.mpr done
  change invoke .blank (functions strict x y) (call "x"::[call "y"]) = some out at ran
  rw [(firstThrow strict x y [call "y"]).2] at ran
  cases ran
  change (do
    guard (text x ≠ text other ∧ text x = text wanted)
    pure (functions strict x y)) = some t at post
  obtain ⟨_,yes,post⟩ := unpack post
  cases post
  by_cases h : text x ≠ text other ∧ text x = text wanted
  · exact ⟨rfl,h⟩
  · simp only [guard,h] at yes
    cases yes

theorem emptyTrace {strict t} (ok : Runs strict .spread t) :
    ∃ last, Objects.Iteration.ArrayBody.Walk layout noBody []
      (first (start .emptySpread strict)) last ∧ last.cursor.source = none ∧ last.heap = t := by
  obtain ⟨out,done,post⟩ := ok
  cases done with
  | failed bad | thrown bad => cases strict <;> cases bad
  | normal got args =>
    cases args with
    | failed | thrown => cases post
    | normal values applied =>
      cases Objects.CallSequence.collect_iff.mp values with
      | next step endStep =>
        cases endStep
        obtain ⟨vs,last⟩ := finish step
        subst vs
        cases strict <;> cases got <;> cases applied with
        | invalid => cases post
        | called _ called => cases called; cases post; exact last

end JsProof.Test262.CallOrder
