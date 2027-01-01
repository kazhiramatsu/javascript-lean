import FlowTemporalParametersDeclare

/-!
Allocate the optional seed array directly from its raw elements, keeping
the sign of a negative zero. The length limit follows from successful
array creation. Every length and element read is hence available in
the same array across future heap extensions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParametersComposition
open Objects Objects.Temporal TemporalParameters
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S A B : Type} {sys : Machine S} {w u t : World S} {e b c : Env} {s : Seed}
  {g : Goal} {h : Helper} {r : Realm} {err : TypeErrorInfo} {strict : Bool}
  {v : Payload} {i j : ObjectId} {x : Row} {k : Key} {ks : List Key} {a : V} {vs : List V}
  {xs ys : List Row} {p : TemporalParameters.Program} {global : Object} {terms : Terms}


open TemporalTypesComposition (array array_iff)

theorem available_array (ok : TemporalTypes.Literal r w vs i t) :
    TemporalTypes.Available t i vs.length 0 vs ∧ w.extendsHeap t := by
  have small : vs.length ≤ Arrays.maxLength := by
    obtain ⟨_,literal,_⟩ := ok
    rw [Arrays.literal,List.length_map] at literal
    split at literal
    · assumption
    · cases literal
  obtain ⟨j,u,other,all,ext⟩ := TemporalTypes.literal r w small
  obtain ⟨rfl,rfl⟩ := deterministic
    ((array_iff (sys:=TemporalWorld.system)).mpr other) (array_iff.mpr ok)
  exact ⟨all,ext⟩

def prepare (g : Goal) (r : Realm) (e : Env) : Seed → Code S Env
  | .empty => .done e
  | .scalar name a => startCell g e (key name) a.raw
  | .array name items => (array r (items.map Atom.raw)).bind fun i =>
      startCell g e (key name) (.object i)

theorem prepare_iff : Runs sys (prepare g r e s) w b t ↔ Prepare g r e w s b t := by
  cases s with
  | empty =>
    exact ⟨(fun h => by cases h; exact .empty),fun h => by cases h; exact .done⟩
  | scalar name a =>
    rw [prepare,startCell_iff]
    constructor
    · rintro ⟨i,rfl⟩; exact .scalar i
    · intro h; cases h with | scalar i => exact ⟨i,rfl⟩
  | array name items =>
    rw [prepare,Runs.bind_iff]
    constructor
    · rintro ⟨i,u,made,init⟩
      obtain ⟨start,rfl⟩ := startCell_iff.mp init
      exact .array (array_iff.mp made) start
    · intro h
      cases h with
      | array made init =>
        exact ⟨_,_,array_iff.mpr made,startCell_iff.mpr ⟨init,rfl⟩⟩

theorem prepared (names : Pending false e (s.keys ++ ks))
    (ok : Prepare g r e w s b t) : Prepared g r s ks e w b t := by
  cases ok with
  | empty => exact ⟨.empty,names,.empty,rfl,World.unchanged _⟩
  | scalar init =>
    exact ⟨.scalar init,initialized names init,.scalar init.get,init.target,World.unchanged _⟩
  | array made init =>
    obtain ⟨items,ext⟩ := available_array made
    exact ⟨.array made init,initialized names init,.array init.get items,init.target,ext⟩

theorem setup_iff (names : Pending false e (s.keys ++ ks)) :
    Runs sys (prepare g r e s) w b t ↔ Prepared g r s ks e w b t :=
  prepare_iff.trans ⟨prepared names,Prepared.setup⟩

end JsProof.Test262.TemporalParametersComposition
