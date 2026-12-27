import ObjectDelete

/-!
Delete applies only to a reference *after* operand evaluation.
The grammar excludes strict unqualified identifiers and private names.
The super check precedes both ToObject and ToPropertyKey.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Deletion
open Values

open Compound (chain Flow chain_iff)
open Compound.Property (Expression Raw)
variable {S E : Type}

inductive Operand (E : Type) where
  | value (v : Value)
  | unresolvable (name : Text)
  | binding (env : E) (name : Text)
  | property (base key : Value)
  | inherited (base key receiver : Value)

structure Hooks (S E : Type) where
  property : Compound.Property.Hooks S
  referenceError : Heap S → Value × Heap S
  deleteBinding : Heap S → E → Text → Option (Outcome S Bool)

abbrev Evaluation (S E : Type) := Heap S → Option (Outcome S (Operand E))

def member (hooks : Compound.Property.Hooks S) (strict : Bool) (h : Heap S) (base raw : Value) :=
  chain (Lineage.coerce hooks.realm h base) fun obj t =>
    chain (Compound.Property.key hooks t raw) fun k u =>
      (remove u obj k).map (enforce strict)

def Member (hooks : Compound.Property.Hooks S) (strict : Bool) (h : Heap S) (base raw : Value) :=
  Flow (Lineage.coerce hooks.realm h base) fun obj t =>
    Flow (Compound.Property.key hooks t raw) fun k u out =>
      ∃ status, Removed u obj k status ∧ enforce strict status = out

def apply (hooks : Hooks S E) (strict : Bool) (h : Heap S) :
    Operand E → Option (Outcome S Bool)
  | .value _ => some (.normal true,h)
  | .unresolvable _ => if strict then none else some (.normal true,h)
  | .binding env name => if strict then none else hooks.deleteBinding h env name
  | .property base raw => member hooks.property strict h base raw
  | .inherited _ _ _ =>
    let (error,t) := hooks.referenceError h
    some (.throwValue error,t)

def Applied (hooks : Hooks S E) (strict : Bool) (h : Heap S) :
    Operand E → Outcome S Bool → Prop
  | .value _,out => out = (.normal true,h)
  | .unresolvable _,out => strict = false ∧ out = (.normal true,h)
  | .binding env name,out => strict = false ∧ hooks.deleteBinding h env name = some out
  | .property base raw,out => Member hooks.property strict h base raw out
  | .inherited _ _ _,out =>
    out = (.throwValue (hooks.referenceError h).1,(hooks.referenceError h).2)

def run (hooks : Hooks S E) (strict : Bool) (operand : Evaluation S E) (h : Heap S) :=
  chain (operand h) fun ref t => apply hooks strict t ref

def Deletes (hooks : Hooks S E) (strict : Bool) (operand : Evaluation S E) (h : Heap S) :=
  Flow (operand h) fun ref t => Applied hooks strict t ref

def computed (base index : Expression S) : Evaluation S E := fun h =>
  chain (base h) fun b t =>
    chain (index t) fun k u => some (.normal (.property b k),u)

variable {hooks : Hooks S E} {ops : Compound.Property.Hooks S} {strict : Bool} {h t u : Heap S}
  {out : Outcome S Bool} {ref : Operand E} {base raw : Value} {operand : Evaluation S E}

theorem member_iff : member ops strict h base raw = some out ↔ Member ops strict h base raw out := by
  apply chain_iff
  intro obj t result
  apply chain_iff
  intro key u status
  constructor
  · intro ok
    obtain ⟨_,removed,equal⟩ := Assign.map_some ok
    exact ⟨_,remove_iff.mp removed,equal⟩
  · rintro ⟨_,rule,rfl⟩
    rw [remove_iff.mpr rule]
    rfl

theorem apply_iff : apply hooks strict h ref = some out ↔ Applied hooks strict h ref out := by
  cases ref with
  | property => exact member_iff
  | value | inherited =>
    constructor
    · intro ok;cases ok;rfl
    · intro ok;rw [Applied] at ok;rw [ok];rfl
  | unresolvable =>
    cases strict
    · constructor
      · intro ok;cases ok;exact ⟨rfl,rfl⟩
      · rintro ⟨_,rfl⟩;rfl
    · constructor
      · intro ok;cases ok
      · rintro ⟨no,_⟩;cases no
  | binding =>
    cases strict
    · exact ⟨fun ok => ⟨rfl,ok⟩,fun ok => ok.2⟩
    · constructor
      · intro ok;cases ok
      · rintro ⟨no,_⟩;cases no

theorem run_iff : run hooks strict operand h = some out ↔ Deletes hooks strict operand h out :=
  chain_iff (fun _ _ _ => apply_iff)

theorem no_get (v : Value) :
    apply hooks strict h (.value v) = some (.normal true,h) := rfl

theorem null_base (ops : Compound.Property.Hooks S) (strict : Bool)
    (nullish : Lineage.Nullish base) (raw : Value) :
    member ops strict h base raw = some (.typeError,h) := by
  rcases nullish with rfl | rfl <;> rfl

theorem index_before_null {lhs idx : Expression S} {e : Value}
    (first : lhs h = some (.normal base,t)) (failed : idx t = some (.throwValue e,u)) :
    run hooks strict (computed lhs idx) h = some (.throwValue e,u) := by
  rw [run,computed,first]
  change chain (chain (idx t) _) _ = _
  rw [failed];rfl

theorem member_success {lhs idx : Expression S}
    (first : lhs h = some (.normal base,t)) (second : idx t = some (.normal raw,u)) :
    run hooks strict (computed lhs idx) h = member hooks.property strict u base raw := by
  rw [run,computed,first]
  change chain (chain (idx t) _) _ = _
  rw [second];rfl

theorem inherited (base raw receiver : Value) :
    apply hooks strict h (.inherited base raw receiver) =
      some (.throwValue (hooks.referenceError h).1,(hooks.referenceError h).2) := rfl

end JsProof.Objects.Deletion
