import FlowKeyedValidTrial

/-!
A power initializer keeps the source model's arbitrary choice of a
Number. Slots that denote the same value have the same observable
behavior. Materialize values in source order and use the length before
insertion for opaque object and symbol identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedValidComposition
open Values Objects Flow.Linear
open Keyed (Table Registered)
open Keyed.RoundTrip (Action)
open KeyedGate (Trace)
variable {reg : Registered} {id : ObjectId} {kind : Keyed.Kind}
  {xs ys : Table} {q : Action} {qs more : List Action}
open KeyedValid
open KeyedValid.Segments (Test Observes Item)
open KeyedValid.Compact (Piece)
open GeneratorMeta (V)
variable {test : Segments.Test} {v : V} {choose : Choices} {g : KeyedValid.Scope} {seen : Bool}
  {pieces tail : List Piece} {parts : List String} {strict : Bool}


abbrev Env := List (String × V)

def values (choose : Choices) (g : KeyedValid.Scope) : Env :=
  g.map fun (name,slot) => (name,slot.value choose)

def lookup (env : Env) (name : String) : Option V :=
  (env.find? (fun p => decide (p.1 = name))).map Prod.snd

theorem lookup_eq (choose : Choices) (g : KeyedValid.Scope) (name : String) :
    lookup (values choose g) name = (KeyedValid.read g name).map (Slot.value choose) := by
  induction g with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨x,y⟩
    unfold lookup KeyedValid.read values
    rw [List.map_cons,List.find?_cons,List.find?_cons]
    dsimp only
    cases decide (x = name) with
    | true => rfl
    | false => exact ih

theorem lookup_iff {name : String} :
    lookup (values choose g) name = some v ↔
      ∃ s, KeyedValid.read g name = some s ∧ s.value choose = v := by
  rw [lookup_eq]
  cases KeyedValid.read g name with
  | none => exact ⟨(fun bad => nomatch bad),fun ⟨_,bad,_⟩ => nomatch bad⟩
  | some s =>
    exact ⟨fun ok => ⟨s,rfl,Option.some.inj ok⟩,by rintro ⟨_,eq,rfl⟩;cases eq;rfl⟩

theorem absent {name : String} :
    lookup (values choose g) name = none ↔ KeyedValid.read g name = none := by
  rw [lookup_eq]
  cases KeyedValid.read g name with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad⟩

def admits (big : Bool) (v : V) := Slot.compatible big (.known v)

theorem admits_iff {big : Bool} : admits big v = true ↔ Compatible big v := by
  cases v with
  | primitive d =>
    cases d <;> cases big <;>
      first | exact ⟨fun _ => rfl,fun _ => rfl⟩ | constructor <;> intro bad <;> cases bad
  | _ => constructor <;> intro bad <;> cases bad

def init (choose : Choices) (env : Env) : KeyedValid.Init → Query.Op V
  | .data d => .done (.primitive d)
  | .bigInt s => fetch (BigIntText.parse s) fun z => .done (.primitive (.big z))
  | .power .. => .done (.primitive (.number (choose env.length)))
  | .symbol _ => .done (.symbol env.length)
  | .alloc _ => .done (.object env.length)
  | .typed k x y =>
    fetch (lookup env x) fun a =>
    fetch (lookup env y) fun b =>
    insist (admits k.big a && admits k.big b) (.done (.object env.length))

theorem length_eq (choose : Choices) (g : KeyedValid.Scope) :
    (values choose g).length = g.length := List.length_map _

theorem init_iff {e : KeyedValid.Init} :
    Trace (init choose (values choose g) e) () v () ↔ Initialized choose g e v := by
  constructor
  · intro ran
    cases e with
    | data => cases (KeyedSchedule.finish.mp ran).1;exact .data
    | power =>
      rw [init,length_eq] at ran
      cases (KeyedSchedule.finish.mp ran).1;exact .power
    | symbol =>
      rw [init,length_eq] at ran
      cases (KeyedSchedule.finish.mp ran).1;exact .symbol
    | alloc =>
      rw [init,length_eq] at ran
      cases (KeyedSchedule.finish.mp ran).1;exact .alloc
    | bigInt =>
      rw [init] at ran
      obtain ⟨_,hit,done⟩ := KeyedSchedule.fetch_iff.mp ran
      cases (KeyedSchedule.finish.mp done).1
      exact .bigInt (BigIntText.parse_iff.mp hit)
    | typed =>
      rw [init] at ran
      obtain ⟨_,readX,rest⟩ := KeyedSchedule.fetch_iff.mp ran
      obtain ⟨_,readY,last⟩ := KeyedSchedule.fetch_iff.mp rest
      obtain ⟨_,left,rfl⟩ := lookup_iff.mp readX
      obtain ⟨_,right,rfl⟩ := lookup_iff.mp readY
      rw [Trace,Query.trace,Query.test,length_eq] at last
      obtain ⟨_,ok,done⟩ := GeneratorMeta.unpack last
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded ok)
      cases done
      exact .typed left right (admits_iff.mp a) (admits_iff.mp b)
  · intro ok
    cases ok with
    | data => exact KeyedSchedule.finish.mpr ⟨rfl,rfl⟩
    | power | symbol | alloc =>
      rw [init,length_eq];exact KeyedSchedule.finish.mpr ⟨rfl,rfl⟩
    | bigInt literal =>
      rw [init,KeyedSchedule.fetch_iff]
      exact ⟨_,BigIntText.parse_iff.mpr literal,KeyedSchedule.finish.mpr ⟨rfl,rfl⟩⟩
    | typed l r a b =>
      rw [init,KeyedSchedule.fetch_iff]
      refine ⟨_,lookup_iff.mpr ⟨_,l,rfl⟩,?_⟩
      rw [KeyedSchedule.fetch_iff]
      refine ⟨_,lookup_iff.mpr ⟨_,r,rfl⟩,?_⟩
      rw [admits_iff.mpr a,admits_iff.mpr b,length_eq]
      exact KeyedSchedule.finish.mpr ⟨rfl,rfl⟩

end JsProof.Test262.KeyedValidComposition
