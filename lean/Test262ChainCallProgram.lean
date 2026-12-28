import Test262ChainCallSuper

/-!
The declaration instantiation precedes body execution. Calls, including the method and a tagged call on a returned arrow, share the heap between assertions. The class construction is evaluated at the position of new B, separately from ordinary call events.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainCall
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open ObjectBox (Brand)

inductive Root where
  | named (x : String)
  | superCall
  deriving Lean.ToExpr

structure Query where
  root : Root
  chain : List (Link V Argument)
  expected : Datum
  deriving Lean.ToExpr

structure Program where
  functions : List (String × Body)
  methodValue : Nat
  queries : List Query
  deriving Lean.ToExpr

def Program.hoisted (p : Program) : Store :=
  p.functions.foldl (fun h (name,body) => plain h name body) initial

def Program.setup (p : Program) : Store := method p.hoisted p.methodValue

def Program.obj (p : Program) := Objects.Value.object (p.hoisted.nodes.length+1)

theorem method_receiver (p : Program) : lookup p.setup "obj" = some p.obj := by
  have eq : (p.hoisted.nodes ++ [GeneratorMeta.fn Brand.function.prototype "fn" 0]).length =
      p.hoisted.nodes.length+1 := by rw [List.length_append]; rfl
  rw [Program.setup,method]
  dsimp only
  rw [bound]
  exact congrArg (fun i => some (Objects.Value.object i)) eq

def beginAt (h : Store) : Root → Option (V × Store)
  | .named x => do pure (← lookup h x,h)
  | .superCall => do
    let (self,t) ← construct h
    pure (.object self,t)

def Started (h : Store) : Root → V → Store → Prop
  | .named x,v,t => lookup h x = some v ∧ t = h
  | .superCall,v,t => ∃ i, v = .object i ∧ Constructed h i t

theorem start_iff {h r v t} : beginAt h r = some (v,t) ↔ Started h r v t := by
  cases r with
  | named =>
    constructor
    · intro ok
      obtain ⟨_,found,eq⟩ := unpack ok
      cases eq
      exact ⟨found,rfl⟩
    · rintro ⟨found,rfl⟩
      exact repack found rfl
  | superCall =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,call,eq⟩ := unpack ok
      cases eq
      exact ⟨_,rfl,construct_iff.mp call⟩
    · rintro ⟨_,rfl,call⟩
      exact repack (construct_iff.mpr call) rfl

def query (h : Store) (q : Query) : Option Store := do
  let (v,u) ← beginAt h q.root
  let (.normal (.primitive actual),t) ← run ops u (.value v) q.chain | none
  guard (Harness.same q.expected actual = true)
  pure t

def Checked (h : Store) (q : Query) (t : Store) : Prop :=
  ∃ v u, Started h q.root v u ∧ Runs ops u (.value v) q.chain
    (.normal (.primitive q.expected),t)

theorem query_iff {h q t} : query h q = some t ↔ Checked h q t := by
  constructor
  · intro ok
    obtain ⟨⟨v,u⟩,began,ok⟩ := unpack ok
    obtain ⟨⟨r,w⟩,ran,ok⟩ := unpack ok
    cases r with
    | normal a =>
      cases a with
      | primitive d =>
        obtain ⟨_,g,eq⟩ := unpack ok
        have same := (Harness.same_iff _ _).mp (allowed g)
        rw [← same] at ran
        cases eq
        exact ⟨_,_,start_iff.mp began,run_iff.mp ran⟩
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨v,u,began,ran⟩
    exact repack (start_iff.mpr began) (repack (run_iff.mpr ran)
      (repack (permit ((Harness.same_iff _ _).mpr rfl)) rfl))

def sequence (h : Store) : List Query → Option Store
  | [] => some h
  | q::qs => do sequence (← query h q) qs

inductive Checks : Store → List Query → Store → Prop where
  | endScript : Checks h [] h
  | more : Checked h q u → Checks u qs t → Checks h (q::qs) t

theorem sequence_iff {h qs t} : sequence h qs = some t ↔ Checks h qs t := by
  induction qs generalizing h with
  | nil =>
    constructor
    · intro ok; cases ok; exact .endScript
    · intro ok; cases ok; rfl
  | cons q qs ih =>
    constructor
    · intro ok
      obtain ⟨_,one,next⟩ := unpack ok
      exact .more (query_iff.mp one) (ih.mp next)
    · intro ok
      cases ok with
      | more one next => exact repack (query_iff.mpr one) (ih.mpr next)

def Event.summary (e : Event) := (e.receiver,e.args.length)

def order (obj : V) : List (V × Nat) :=
  [(.undef,0),(.undef,0),(obj,0)] ++ List.replicate 9 (.undef,0) ++ [(.undef,1)]

def trace (p : Program) (t : Store) : Prop :=
  t.extra.calls.map Event.summary =
    order p.obj

instance (p : Program) (t : Store) : Decidable (trace p t) := by
  unfold trace
  infer_instance

def check (p : Program) : Bool :=
  (sequence p.setup p.queries).any fun t => decide (trace p t)

def Effects (p : Program) := ∃ t, Checks p.setup p.queries t ∧ trace p t

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  unfold check
  cases ran : sequence p.setup p.queries with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,history,_⟩
      exact nomatch ran.symm.trans (sequence_iff.mpr history)
  | some t =>
    rw [Option.any_some]
    constructor
    · exact fun yes => ⟨_,sequence_iff.mp ran,of_decide_eq_true yes⟩
    · rintro ⟨u,history,events⟩
      cases Option.some.inj (ran.symm.trans (sequence_iff.mpr history))
      exact decide_eq_true events

end JsProof.Test262.ChainCall
