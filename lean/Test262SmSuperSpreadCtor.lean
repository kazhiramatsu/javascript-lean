import Test262SmSuperSpreadRead
import Test262SmSuperOnceCall

/-!
The base class performs its actual SameValue assertions in argument order after the fresh receiver has been allocated. The explicit-spread case also writes the receiver. Each class extension verifies the prototype and constructor links.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSpread
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open Objects.Iteration

abbrev writes := key "calledBase"

def checks : List V → List Nat → Bool
  | [],[] => true
  | x::xs,n::ns => Properties.same x (num n) && checks xs ns
  | _,_ => false

inductive Matches : List V → List Nat → Prop
  | nil : Matches [] []
  | more : Properties.same x (num n) = true → Matches xs ns → Matches (x::xs) (n::ns)

theorem checks_iff {xs ns} : checks xs ns = true ↔ Matches xs ns := by
  induction xs generalizing ns with
  | nil =>
    cases ns with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | cons x xs ih =>
    cases ns with
    | nil => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
    | cons n ns =>
      rw [checks,Bool.and_eq_true_iff,ih]
      exact ⟨fun step => .more step.1 step.2,fun ok => by cases ok with | more head rest => exact ⟨head,rest⟩⟩

def code (record : Bool) (ns : List Nat) (xs : List V) : FunctionNew.Base.Body Unit :=
  fun i h => do
    guard (checks xs ns)
    if record then SmSuperOnce.body writes (flag true) i h else FunctionNew.noop i h

def builder (record : Bool) (ns : List Nat) : Build :=
  TargetSuper.build (fun _ _ => code record ns)

def Built (record : Bool) (ns : List Nat) (h : Store) (xs : List V) (n i : Nat) (u : Store) :=
  FunctionNew.Base.Constructed deny (code record ns xs) 0 n h.nodes.length h (.normal (.object i),u)

theorem build_iff {record ns h f xs n i u} :
    builder record ns h f xs n = some (i,u) ↔ Built record ns h xs n i u := by
  unfold builder TargetSuper.build
  constructor
  · intro done
    refine FunctionNew.Base.construct_iff.mp ?_
    cases ran : FunctionNew.Base.construct deny (code record ns xs) 0 n h.nodes.length h with
    | none => rw [ran] at done;cases done
    | some out =>
      rw [ran] at done
      cases out with
      | mk c t =>
        cases c with
        | normal a => cases a <;> cases done;rfl
        | _ => cases done
  · intro ran
    rw [FunctionNew.Base.construct_iff.mpr ran];rfl

def Effect (record : Bool) (h : Store) (i : Nat) (u : Store) : Prop :=
  if record then SmSuperOnce.Write writes (flag true) h i u else u = h

theorem code_effect {record ns xs i h out}
    (ran : code record ns xs i h = some out) :
    Matches xs ns ∧ ∃ t, Effect record h i t ∧ out = (.normal .undef,t) := by
  obtain ⟨_,valid,ok⟩ := unpack ran
  refine ⟨checks_iff.mp (guarded valid),?_⟩
  cases record with
  | true => exact SmSuperOnce.body_iff.mp ok
  | false => cases ok;exact ⟨_,rfl,rfl⟩

theorem Built.effects {record ns h xs n i t} (b : Built record ns h xs n i t) :
    Matches xs ns ∧ ∃ proto fresh,
      Get deny h n (key "prototype") (.object n) h.nodes.length (.normal proto,h) ∧
      h.allocate (FunctionNew.Base.fresh 0 proto) = (i,fresh) ∧ h.node i = none ∧
      Effect record fresh i t := by
  have extract : ∀ out, FunctionNew.Base.Constructed deny (code record ns xs) 0 n h.nodes.length h out →
      out = (.normal (.object i),t) →
      Matches xs ns ∧ ∃ proto fresh,
        Get deny h n (key "prototype") (.object n) h.nodes.length (.normal proto,h) ∧
        h.allocate (FunctionNew.Base.fresh 0 proto) = (i,fresh) ∧ h.node i = none ∧
        Effect record fresh i t := by
    intro out actual equal
    cases actual with
    | entered read allocated action =>
      obtain ⟨checked,_,effect,rfl⟩ := code_effect action
      cases equal
      cases SmSuperDispatch.unchanged read
      exact ⟨checked,_,_,read,allocated,(FunctionNew.Base.entered_at allocated).1,effect⟩
    | _ => cases equal
  exact extract _ b rfl

def install (h : Store) (name : String) (arity : Nat) :=
  TargetSuper.fresh TargetSuper.origin name arity h

-- The selected class and method identities are fixed by the immediately
-- preceding class declarations. Validate each prototype read in its store.
def define (parent : Nat) (h : Store) (name : String) (arity : Nat) : Option Store := do
  guard (method h parent (key "prototype") (parent-1))
  pure (TargetSuper.fresh ⟨parent,some (parent-1)⟩ name arity h)

def Defined (parent : Nat) (h : Store) (name : String) (arity : Nat) (t : Store) :=
  Indexed.read h parent (key "prototype") = some (.object (parent-1)) ∧
    t = TargetSuper.fresh ⟨parent,some (parent-1)⟩ name arity h

theorem define_iff {p h name arity t} :
    define p h name arity = some t ↔ Defined p h name arity t := by
  constructor
  · intro yes
    obtain ⟨_,hit,done⟩ := unpack yes
    cases done;exact ⟨method_iff.mp (guarded hit),rfl⟩
  · rintro ⟨hit,rfl⟩
    unfold define
    rw [method_iff.mpr hit];rfl

theorem Defined.links {p h name arity t} (ok : Defined p h name arity t) :
    TargetSuper.extendsFrom h p (p-1) ∧
    t.node h.nodes.length = some (TargetSuper.proto (some (p-1)) (h.nodes.length+1)) ∧
    t.node (h.nodes.length+1) = some (TargetSuper.constructor name arity p h.nodes.length) := by
  obtain ⟨hit,rfl⟩ := ok
  have made := (TargetSuper.materialized ⟨p,some (p-1)⟩ name arity h).2.2
  exact ⟨TargetSuper.heritage (get_iff.mp (Indexed.get_data hit deny)),made.1,made.2.1⟩

end JsProof.Test262.SmSuperSpread
