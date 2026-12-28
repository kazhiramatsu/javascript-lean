import Test262ArrayNeedleSetup

/-!
Resolve the array method before evaluating the search argument. The
call returns an index, a miss or fails this normal-only profile. The
assertion compares either the index or a separately rounded quotient.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayNeedle
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum number Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal wrappers)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected arrayProto arrayCtor objectCtor)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get)
open ArrayThis.Read (returned)
open ArrayDelete.Read (location)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName methodRef ops plain_ops)
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (quotient)

def Check.request (q : Check) (v : V) : Request :=
  ⟨q.method,.object source,v,q.start.map (fun x => .primitive (.number x))⟩

def Check.observe (q : Check) (v : V) : Option V := do
  let some x := q.divisorOf | return v
  let .primitive (.number y) := v | none
  return .primitive (.number (← quotient x y))

def available (h : Memory) (q : Check) :=
  checkedField h source (key (methodName q.method)) (.object (methodRef q.method))

def act (l : Locals) (q : Check) (h : Memory) : Option Memory := do
  guard (available h q)
  let (v,a) ← resolve l h q.needle
  let (.normal answer,t) ← ArraySearch.Gap.run ops a (q.request v) | none
  let seen ← q.observe answer
  guard (!t.extra.bad && Properties.same seen (.primitive q.expected))
  return t

def Acted (l : Locals) (q : Check) (h t : Memory) :=
  available h q = true ∧
    ∃ v a answer seen, resolve l h q.needle = some (v,a) ∧
      (ArraySearch.Gap.run ops a (q.request v)).isSome = true ∧
      Replayed ops a (q.request v) (.normal answer,t) ∧ q.observe answer = some seen ∧
      (!t.extra.bad && Properties.same seen (.primitive q.expected)) = true

variable {h t : Memory} {l : Locals} {q : Check}

theorem act_iff : act l q h = some t ↔ Acted l q h t := by
  constructor
  · intro ok
    obtain ⟨_,access,rest⟩ := unpack ok
    obtain ⟨⟨_,_⟩,read,rest⟩ := unpack rest
    obtain ⟨⟨status,_⟩,ran,last⟩ := unpack rest
    cases status with
    | normal =>
      obtain ⟨_,obs,rest⟩ := unpack last
      obtain ⟨_,seen,done⟩ := unpack rest
      cases done
      exact ⟨guarded access,_,_,_,_,read,by rw [ran];rfl,
        ArraySearch.Gap.run_sound plain_ops ran,obs,guarded seen⟩
    | _ => cases last
  · rintro ⟨access,v,a,answer,seen,read,present,ran,obs,passed⟩
    cases hit : ArraySearch.Gap.run ops a (q.request v) with
    | none => rw [hit] at present;cases present
    | some out =>
      rw [ArraySearch.Gap.agreement (ArraySearch.Gap.run_sound plain_ops hit) ran] at hit
      rw [act,access]
      dsimp only [Bind.bind,Option.bind]
      rw [read]
      dsimp only [Bind.bind,Option.bind]
      rw [hit]
      dsimp only [Bind.bind,Option.bind]
      rw [obs]
      dsimp only [Bind.bind,Option.bind]
      rw [passed]
      rfl

theorem first_or_miss (ok : Acted l q h t) :
    Get IteratorCells.invoke h source (key (methodName q.method)) (.object source)
      h.nodes.length (.normal (.object (methodRef q.method)),h) ∧
    ∃ needle a result seen, resolve l h q.needle = some (needle,a) ∧
      Accounted ops a (q.request needle) result t ∧ q.observe result = some seen ∧
      Properties.same seen (.primitive q.expected) = true := by
  obtain ⟨acc,_,_,_,_,read,_,run,obs,seen⟩ := ok
  exact ⟨checked_get acc,_,_,_,_,read,ArraySearch.Gap.accounted run,obs,
    (Bool.and_eq_true_iff.mp seen).2⟩

theorem positive_zero (method : q.method ≠ .includes) (ratio : q.divisorOf = some (.ofNat 1)) :
    q.observe (ArraySearch.answer q.method (some 0)) = some (.primitive (.number .posInfinity)) := by
  rw [ArraySearch.Gap.zero_answer method,Check.observe,ratio]
  change (quotient _ _ >>= _) = _
  rw [signed_quotients.1];rfl
end JsProof.Test262.ArrayNeedle
