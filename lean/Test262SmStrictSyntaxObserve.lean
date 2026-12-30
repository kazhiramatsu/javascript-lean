import Test262SmStrictSyntaxShell
import ObjectDynamicFunction

/-!
An independent heap projection for the helper. The SyntaxError value allocated on failure inherits the prototype read from the same constructor. Successful pairs visit both requests in strict-first order and preserve older identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictSyntax
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

abbrev Store := Heap Unit
def prototype : Object := {prototype := some 0}
def ctor : Object :=
  {properties := [(GeneratorMeta.key "prototype",.data (.object 1) false false false)]}
def initial : Store := ⟨[{},prototype,ctor],()⟩
def Ready (h : Store) := h.node 2 = some ctor ∧ h.node 1 = some prototype
theorem ready : Ready initial := ⟨rfl,rfl⟩

def calls : Calls Unit := fun _ _ _ h => (.typeError,h)
def parent : HasInstance.Read Unit := fun h i => do
  pure (.normal (← h.node i).prototype,h)
def errorObj : Object := {prototype := some 1}
def next (h : Store) := (h.allocate errorObj).2

structure Caught (h t : Store) : Prop where
  fresh : h.node h.nodes.length = none
  error : t.node h.nodes.length = some errorObj
  descriptor : Get calls t 2 (GeneratorMeta.key "prototype") (.object 2) 1 (.normal (.object 1),t)
  inherits : HasInstance.Visited parent 1 t h.nodes.length (.normal true,t)
  older : ∀ i obj, h.node i = some obj → t.node i = some obj
  size : t.nodes.length = h.nodes.length + 1

theorem Ready.after {h : Store} (ok : Ready h) : Ready (next h) :=
  ⟨Heap.allocate_preserves ok.1 errorObj,Heap.allocate_preserves ok.2 errorObj⟩

theorem Ready.caught {h : Store} (ok : Ready h) : Caught h (next h) := by
  refine ⟨h.allocate_fresh errorObj, h.node_allocate errorObj,
    ⟨_,.own ok.after.1 rfl,.data⟩,.found ?_,
    fun _ _ hit => Heap.allocate_preserves hit errorObj,?_⟩
  · unfold parent
    rw [show (next h).node h.nodes.length = some errorObj from h.node_allocate errorObj]
    rfl
  · unfold next Heap.allocate
    simp only [List.length_append,List.length_cons,List.length_nil]

def Probe.detects : Probe → Bool
  | .failed | .raised => true
  | _ => false

inductive Effect (h : Store) : Probe → Store → Prop where
  | normal : p.detects = false → Effect h p h
  | caught : p.detects = true → Caught h t → Effect h p t

-- Only error identities and their prototype chains are visible to the
-- helper. Non-escaping objects are omitted from this heap projection.
inductive Steps (pred : Request → Prop) : List Request → Store → Store → Prop where
  | nil : Steps pred [] h h
  | step : pred r → Effect h r.test u → Steps pred xs u t → Steps pred (r::xs) h t

variable {pred : Request → Prop} {xs : List Request} {h t : Store}

theorem steps {h : Store} (ok : Ready h) (all : ∀ q ∈ xs, pred q) :
    ∃ t, Steps pred xs h t := by
  induction xs generalizing h with
  | nil => exact ⟨h,.nil⟩
  | cons r rs ih =>
    have head := all r (.head _)
    have tail : ∀ q ∈ rs, pred q := fun q mem => all q (.tail _ mem)
    cases e : r.test.detects with
    | false =>
      obtain ⟨t,rest⟩ := ih ok tail
      exact ⟨t,.step head (.normal e) rest⟩
    | true =>
      obtain ⟨t,rest⟩ := ih ok.after tail
      exact ⟨t,.step head (.caught e ok.caught) rest⟩

theorem Steps.each (run : Steps pred xs h t) : ∀ q ∈ xs, pred q := by
  induction run with
  | nil => intro q mem; cases mem
  | step checked _ _ ih =>
    intro q mem
    cases mem with
    | head => exact checked
    | tail _ m => exact ih _ m

def count : List Request → Nat
  | [] => 0
  | r::rs => if r.test.detects then count rs + 1 else count rs

theorem Steps.post (run : Steps pred xs h t) :
    t.nodes.length = h.nodes.length + count xs ∧
    ∀ i obj, h.node i = some obj → t.node i = some obj := by
  induction run with
  | nil => exact ⟨rfl,fun _ _ x => x⟩
  | step _ action _ ih =>
    cases action with
    | normal e => rw [count,e]; exact ih
    | caught e c =>
      refine ⟨?_,fun i obj x => ih.2 i obj (c.older i obj x)⟩
      rw [count,e,ih.1,c.size]
      exact Nat.succ_add _ _

def requested (p : Program) := p.flatMap Row.requests
def checkAll (f : Oracle) (p : Program) := !p.isEmpty && p.all (accept f)

def Verified (pred : Request → Prop) (p : Program) : Prop :=
  p ≠ [] ∧ ∃ t, Steps pred (requested p) initial t

theorem all_iff {f : Oracle} {p : Program}
    (correct : ∀ r, f r = some true ↔ pred r) :
    p.all (accept f) = true ↔ ∀ r ∈ requested p, pred r := by
  induction p with
  | nil =>
    exact ⟨(fun _ q mem => nomatch mem), fun _ => rfl⟩
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true,accept_iff,invoke_iff,ih]
    change _ ↔ ∀ q ∈ r.requests ++ requested rs, pred q
    constructor
    · rintro ⟨head,tail⟩ q mem
      cases List.mem_append.mp mem with
      | inl h => exact (correct q).mp (head q h)
      | inr h => exact tail q h
    · intro ok
      exact ⟨fun q mem => (correct q).mpr (ok q (List.mem_append.mpr (.inl mem))),
        fun q mem => ok q (List.mem_append.mpr (.inr mem))⟩

theorem verified_iff {f : Oracle} {p : Program}
    (correct : ∀ r, f r = some true ↔ pred r) :
    checkAll f p = true ↔ Verified pred p := by
  rw [checkAll,Bool.and_eq_true,all_iff correct]
  constructor
  · rintro ⟨nz,all⟩
    exact ⟨(fun eq => by subst p; cases nz),steps ready all⟩
  · rintro ⟨ne,t,run⟩
    refine ⟨?_,run.each⟩
    cases p with
    | nil => exact (ne rfl).elim
    | cons => rfl

end JsProof.Test262.SmStrictSyntax
