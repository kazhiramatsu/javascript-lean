import Test262DeleteOrdinaryBinding

/-!
Require every observation after deletion. The direct eval grammar has
one delete and no declarations. Its caller's bindings remain visible.
The with branch checks the actual object and invokes HasBinding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteOrdinary
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant require_eq)
open AssignmentVariable (global scope ctx)

def readGlobal (strict : Bool) (h : World) (x : String) : Option V := do
  let (.normal v,_) ← AssignmentVariable.read strict x h | none
  return v

def Query.readValue (strict : Bool) (h : World) : Query → Option V
  | .read (.name x) => readGlobal strict h x
  | .read (.member x v) => do
    let .object id ← readGlobal strict h x | none
    let (.normal k,_) ← Objects.Compound.Property.key CompoundAccess.plain h v | none
    ObjectBox.read h id k
  | .kind x => do return ObjectBox.typeof h (← readGlobal strict h x)
  | .array => do
    let .object id ← readGlobal strict h "a" | none
    return flag (h.extra.arrays.contains id)
  | .own => do
    let .object id ← readGlobal strict h "o" | none
    let o ← h.node id
    return flag (o.own (key "foo")).isSome

def checks (strict : Bool) (h : World) (observations : List (Query × V)) :=
  observations.all fun pair => decide (pair.1.readValue strict h = some pair.2)

def caught (reference : Bool) (t : World) : Objects.Completion Bool → Bool
  | .typeError => !reference
  | .throwValue e => reference && CompoundEnv.referenceMatch t e
  | _ => false

def Placement.run (strict : Bool) (ref : Ref) (h : World) : Placement → Option World
  | .direct expected => do
    let (.normal result,t) ← ref.run strict scope h | none
    guard (decide (flag result = expected))
    return t
  | .store => DeleteOrdinary.store strict scope ref h
  | .eval => do
    guard (decide (readGlobal strict h "eval" = some (.object CompoundEnv.initial.nodes.length)))
    DeleteOrdinary.store strict scope ref h
  | .within => do
    guard (strict = false)
    let .object id ← readGlobal strict h "o" | none
    DeleteOrdinary.store false (.object id true::scope) ref h
  | .throws reference => do
    let (exit,t) ← ref.run strict scope h
    guard (caught reference t exit)
    return t

def Placement.Observed (strict : Bool) (ref : Ref) (h t : World) : Placement → Prop
  | .direct expected =>
    ∃ result, ref.Deleted strict scope h (.normal result,t) ∧ flag result = expected
  | .store => Stored strict scope ref h t
  | .eval =>
    readGlobal strict h "eval" = some (.object CompoundEnv.initial.nodes.length) ∧
    Stored strict scope ref h t
  | .within => strict = false ∧ ∃ id, readGlobal strict h "o" = some (.object id) ∧
    Stored false (.object id true::scope) ref h t
  | .throws reference =>
    ∃ exit, ref.Deleted strict scope h (exit,t) ∧ caught reference t exit = true

variable {strict : Bool} {ref : Ref} {h t : World} {place : Placement}

theorem placed_iff : place.run strict ref h = some t ↔ place.Observed strict ref h t := by
  cases place with
  | store => exact store_iff
  | eval =>
    rw [Placement.run,Placement.Observed]
    constructor
    · intro ok
      obtain ⟨_,eq,ran⟩ := unpack ok
      exact ⟨of_decide_eq_true (guarded eq),store_iff.mp ran⟩
    · rintro ⟨eq,ran⟩
      exact repack (require_eq eq) (store_iff.mpr ran)
  | within =>
    rw [Placement.run,Placement.Observed]
    constructor
    · intro ok
      cases strict with
      | true => cases ok
      | false =>
        obtain ⟨_,_,ok⟩ := unpack ok
        obtain ⟨base,read,ok⟩ := unpack ok
        cases base <;> try cases ok
        exact ⟨rfl,_,read,store_iff.mp ok⟩
    · rintro ⟨rfl,_,read,ran⟩
      exact repack (x := ()) rfl (repack read (store_iff.mpr ran))
  | direct expected =>
    rw [Placement.run,Placement.Observed]
    constructor
    · intro ok
      obtain ⟨⟨status,_⟩,run,ok⟩ := unpack ok
      cases status <;> try cases ok
      obtain ⟨_,eq,done⟩ := unpack ok
      cases done
      exact ⟨_,Deletion.run_iff.mp run,of_decide_eq_true (guarded eq)⟩
    · rintro ⟨_,run,eq⟩
      exact repack (Deletion.run_iff.mpr run) (repack (require_eq eq) rfl)
  | throws =>
    rw [Placement.run,Placement.Observed]
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,run,ok⟩ := unpack ok
      obtain ⟨_,eq,done⟩ := unpack ok
      cases done
      exact ⟨_,Deletion.run_iff.mp run,guarded eq⟩
    · rintro ⟨_,run,eq⟩
      refine repack (Deletion.run_iff.mpr run) ?_
      dsimp only
      rw [eq]
      rfl

theorem all_queries {list : List (Query × V)} (ok : checks strict h list = true)
    {q : Query} {v : V} (mem : (q,v) ∈ list) : q.readValue strict h = some v := by
  unfold checks at ok
  induction mem with
  | head =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact of_decide_eq_true ok.1
  | tail _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ih ok.2
end JsProof.Test262.DeleteOrdinary
