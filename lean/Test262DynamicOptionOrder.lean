import Test262DynamicOptionOrderRead

/-!
A Script with no supplied dependencies and a host that declines the bare name 1. Both arguments have synchronous effects and the empty error arm has none. The complete graph has one file, the two runs are checked in the same fresh realm shape and the final assertion returns undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Order
open Values
open Objects.Assign (lengthKey indexKey bind_some_iff)

def same (h : Store) (k : Objects.Key) (d : Datum) : Bool :=
  match lookup h k with
  | none => false
  | some v => Harness.same v d

def verify (p : Program) (h : Store) : Bool :=
  same h lengthKey (.number (.ofNat p.size)) &&
    same h (indexKey 0) (.text p.expectedFirst) &&
    same h (indexKey 1) (.text p.expectedSecond)

structure Checked (p : Program) : Prop where
  size : Harness.Returns (some true) (.number (.ofNat 2)) (.number (.ofNat p.size))
  first : Harness.Returns (some true) (.text p.first) (.text p.expectedFirst)
  second : Harness.Returns (some true) (.text p.second) (.text p.expectedSecond)

theorem verify_iff (p : Program) : verify p (after p.first p.second).log = true ↔ Checked p := by
  have observes := final_log p.first p.second
  unfold verify same
  rw [observes.length,observes.first,observes.second,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨.sameValue a,.sameValue b,.sameValue c⟩
  · rintro ⟨a,b,c⟩
    cases a with
    | sameValue ha =>
      cases b with
      | sameValue hb =>
        cases c with
        | sameValue hc => exact ⟨⟨ha,hb⟩,hc⟩

def check : List Modules.File → Bool
  | [root] =>
    match decode root.source with
    | none => false
    | some p => verify p (after p.first p.second).log
  | _ => false

structure Completed (strict : Bool) (source : String) (p : Program) : Prop where
  raw : Parsed strict source p
  first : Pushed initial p.first (.ofNat 1) (one p.first)
  second : Pushed (one p.first) p.second (.ofNat 2) (two p.first p.second)
  dispatched : (operands p.first p.second >>= request) =
    some (ascii "1",after p.first p.second)
  array : Log (after p.first p.second).log p.first p.second
  asserts : Checked p
  host : ∀ reason early, ∃ s t,
    notify (after p.first p.second).tasks (ascii "1") reason early = some s ∧ Handled reason s t

def Pass (strict : Bool) (files : List Modules.File) : Prop :=
  ∃ root p, files = [root] ∧ Completed strict root.source p

theorem sound {files} (h : check files = true) : ∀ strict, Pass strict files := by
  intro strict
  match files with
  | [] | _::_::_ => cases h
  | [root] =>
    rw [check] at h
    split at h
    next => cases h
    next p parsed_ =>
      exact ⟨root,p,rfl,parsed parsed_ strict,pushed (push_first _),pushed (push_next _ _),
        issued _ _,final_log _ _,(verify_iff _).mp h,handled _ _⟩

theorem check_iff (strict : Bool) (files) : check files = true ↔ Pass strict files := by
  refine ⟨fun h => sound h strict,?_⟩
  rintro ⟨root,p,rfl,ok⟩
  rw [check,ok.raw.source]
  exact (verify_iff _).mpr ok.asserts

theorem Completed.preserves {strict source p} (ok : Completed strict source p) :
    p.first = p.expectedFirst ∧ p.second = p.expectedSecond ∧
      Number.ofNat p.size = Number.ofNat 2 := by
  obtain ⟨n,x,y⟩ := ok.asserts
  cases n with
  | sameValue length =>
    cases x with
    | sameValue a =>
      cases y with
      | sameValue b =>
        exact ⟨Datum.text.inj ((Harness.same_iff _ _).mp a),
          Datum.text.inj ((Harness.same_iff _ _).mp b),
          (Datum.number.inj ((Harness.same_iff _ _).mp length)).symm⟩

end JsProof.Test262.DynamicOption.Order
