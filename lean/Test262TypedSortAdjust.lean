import Test262TypedSortAdjustRead
import Test262TypedSortAdjustFlow

/-!
Both loops, including the length-tracking shrinkage check, are verified
over every allowed nonempty schedule and every compatible order, for
each constructor and either byte order. No fixed comparison algorithm
or fixed call count is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortAdjust
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
open TypedSortResize (observes)
open TypedArrayFamily (Visits)

def predicted (track : Bool) : Nat → Option Check
  | 6 => some (.exactArray (data (rising ++ [0,0])))
  | 2 => some (if track then .members 2 (data source) 0 (data source) 1
    else .exactArray (data [10,9]))
  | _ => none

def verify (p : Program) :=
  decide (p.fixed.count = p.tracking.count ∧
    predicted false p.fixed.count = some p.fixed.post ∧
    predicted true p.tracking.count = some p.tracking.post)

theorem checkLoop {r : Row} {track : Bool} (ok : predicted track r.count = some r.post)
    (e : Element) (le : Bool) : Run track r e le := by
  obtain ⟨n,obs⟩ := r
  change predicted track n = some obs at ok
  by_cases grow : n = 6
  · cases grow
    have equal := Option.some.inj ok
    cases equal
    apply execute (by decide) (by decide)
    intro b image ys perm
    have eq : ys = rising := ordered perm
    cases eq
    obtain ⟨t,d,ret,values⟩ := growing track image
    have read := observes ret.image
    rw [values] at read
    exact ⟨t,d,ret,.exactArray read⟩
  by_cases cut : n = 2
  · cases cut
    cases track with
    | false =>
      have equal := Option.some.inj ok
      cases equal
      apply execute (by decide) (by decide)
      intro b image ys perm
      obtain ⟨ret,values⟩ := fixed image perm.1
      have read := observes ret.image
      rw [values] at read
      exact ⟨_,b,ret,.exactArray read⟩
    | true =>
      have equal := Option.some.inj ok
      cases equal
      apply execute (by decide) (by decide)
      exact fun _ image _ perm => shrink image perm.1
  have missing : predicted track n = none := by
    rw [predicted] <;> assumption
  rw [missing] at ok
  cases ok

structure Diagnostic (p : Program) : Prop where
  sameSize : p.fixed.count = p.tracking.count
  possible : ∀ big, ∃ qs ys, Queries big qs ∧ qs ≠ [] ∧ Compatible p.fixed.count big ys
  fixed : ∀ le enabled, Visits (fun e => Run false p.fixed e le)
    (ForOf.Resize.constructors enabled)
  tracking : ∀ le enabled, Visits (fun e => Run true p.tracking e le)
    (ForOf.Resize.constructors enabled)

theorem verified {p : Program} (ok : verify p = true) : Diagnostic p := by
  obtain ⟨same,fixed,tracking⟩ := of_decide_eq_true ok
  refine ⟨same,?_,fun le _ => TypedArrayFamily.visits_iff.mpr (fun e _ => checkLoop fixed e le),
    fun le _ => TypedArrayFamily.visits_iff.mpr (fun e _ => checkLoop tracking e le)⟩
  intro big
  obtain ⟨qs,ok,nonempty⟩ := possible big
  exact ⟨qs,rising,ok,nonempty,compatible _ _⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Diagnostic p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSortAdjust
