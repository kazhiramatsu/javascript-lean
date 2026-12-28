import Test262ArrowShapeRealm

/-!
Ordinary [[Get]] and [[Set]] run the inherited accessor only. The assignment
literal survives the abrupt completion. The next assertion sees the same arrow.
The result is characterized for every finite list and each accessor layout.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowShape
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Classes.Restricted (RestrictedKey)
open GeneratorMeta (fn flag)

inductive Action where
  | own (k : RestrictedKey) (expected : Bool) (message : Text)
  | get (k : RestrictedKey)
  | put (k : RestrictedKey)
  deriving Repr, Lean.ToExpr

def literal : Object := {prototype := some 0}

def own (h : Store) (i : ObjectId) (k : RestrictedKey) : Option Bool := do
  let o ← h.node i
  pure (o.own (key k.text)).isSome

/-- A completed callback must throw TypeError. Both operations use the
same function object as receiver. The setter input is evaluated first. -/
def step (h : Store) (i : ObjectId) : Action → Option Store
  | .own k expected _ => do
    let answer ← own h i k
    guard (Harness.same (.flag answer) (.flag expected) = true)
    pure h
  | .get k => do
    let (.typeError,u) ← Objects.get invoke h i (key k.text) (.object i) 3 | none
    pure u
  | .put k => do
    let (j,t) := h.allocate literal
    let (.typeError,u) ← Objects.set invoke t i (key k.text) (.object j) (.object i) 3 | none
    pure u

inductive Step (h : Store) (i : ObjectId) : Action → Store → Prop where
  | own : h.node i = some o → (o.own (key k.text)).isSome = expected →
      Step h i (.own k expected message) h
  | get : Objects.Get invoke h i (key k.text) (.object i) 3 (.typeError,u) →
      Step h i (.get k) u
  | put : h.allocate literal = (j,t) →
      Objects.Set invoke t i (key k.text) (.object j) (.object i) 3 (.typeError,u) →
      Step h i (.put k) u

theorem step_iff {h i a u} : step h i a = some u ↔ Step h i a u := by
  constructor
  · intro ok
    cases a with
    | own k e msg =>
      obtain ⟨b,got,after⟩ := unpack ok
      obtain ⟨o,node,result⟩ := unpack got
      cases Option.some.inj result
      obtain ⟨_,same,final⟩ := unpack after
      cases Option.some.inj final
      exact .own node (Datum.flag.inj ((Harness.same_iff _ _).mp (allowed same)))
    | get k =>
      obtain ⟨⟨c,t⟩,read,out⟩ := unpack ok
      cases c with
      | typeError => cases Option.some.inj out; exact .get (Objects.get_iff.mpr read)
      | _ => cases out
    | put k =>
      obtain ⟨⟨c,t⟩,write,out⟩ := unpack ok
      cases c with
      | typeError => cases Option.some.inj out; exact .put rfl (Objects.set_iff.mpr write)
      | _ => cases out
  · intro s
    cases s with
    | own node expected =>
      subst_vars
      exact repack (repack node rfl) (repack (permit ((Harness.same_iff _ _).mpr rfl)) rfl)
    | get read => exact repack (Objects.get_iff.mp read) rfl
    | put made write =>
      rw [step,made]
      exact repack (Objects.set_iff.mp write) rfl

def Action.good : Action → Bool
  | .own _ expected _ => !expected
  | _ => true

def Action.after (l : Layout) (h : Store) (i : ObjectId) : Action → Store
  | .own .. => h
  | .get k => record h (l.getter k) (.object i) []
  | .put k =>
    let (j,t) := h.allocate literal
    record t (l.setter k) (.object i) [.object j]

variable {l : Layout} {h : Store} {i : ObjectId} {name : String} {b : Body}

theorem Live.action (s : Live l h i name b) (a : Action) :
    step h i a = if a.good then some (a.after l h i) else none := by
  cases a with
  | own k expected msg =>
    have empty : own h i k = some false := repack s.target (by rw [b.absent name k]; rfl)
    rw [step,empty]
    cases expected <;> rfl
  | get k => exact step_iff.mpr (.get (s.getter k))
  | put k => exact step_iff.mpr (.put rfl ((s.allocate literal).setter k _))

theorem Live.next (s : Live l h i name b) (a : Action) :
    Live l (a.after l h i) i name b := by
  cases a with
  | own _ _ _ => exact s
  | get k => exact s.recorded _ _ _
  | put k => exact (s.allocate _).recorded _ _ _

def loop (i : ObjectId) (h : Store) : List Action → Option Store
  | [] => some h
  | a::as => do loop i (← step h i a) as

inductive Trace (i : ObjectId) : Store → List Action → Store → Prop where
  | nil : Trace i fromHeap [] fromHeap
  | cons : Step fromHeap i a t → Trace i t rest u → Trace i fromHeap (a::rest) u

theorem trace_iff {u acts} : loop i h acts = some u ↔ Trace i h acts u := by
  constructor
  · induction acts generalizing h with
    | nil => intro ok; cases ok; exact .nil
    | cons a rest ih =>
      intro ok
      obtain ⟨_,ev,after⟩ := unpack ok
      exact .cons (step_iff.mp ev) (ih after)
  · intro steps
    induction steps with
    | nil => rfl
    | cons act _ ih => exact repack (step_iff.mpr act) ih

def after (l : Layout) (i : ObjectId) (h : Store) : List Action → Store
  | [] => h
  | a::as => after l i (a.after l h i) as

theorem Live.trace (s : Live l h i name b) (acts : List Action) :
    loop i h acts = (if acts.all Action.good then some (after l i h acts) else none) ∧
    Live l (after l i h acts) i name b := by
  induction acts generalizing h with
  | nil => exact ⟨rfl,s⟩
  | cons a rest ih =>
    obtain ⟨tail,live⟩ := ih (s.next a)
    refine ⟨?_,live⟩
    rw [loop,s.action,List.all_cons,after]
    cases a.good with
    | false => rfl
    | true => exact tail

theorem Live.trace_iff (s : Live l h i name b) {acts u} :
    Trace i h acts u ↔ acts.all Action.good = true ∧ u = after l i h acts := by
  rw [← ArrowShape.trace_iff,(s.trace acts).1]
  cases acts.all Action.good with
  | false => constructor <;> intro h <;> cases h <;> contradiction
  | true => exact ⟨fun ok => ⟨rfl,(Option.some.inj ok).symm⟩,fun ok => by rw [ok.2];rfl⟩

end JsProof.Test262.ArrowShape
