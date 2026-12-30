import Test262SmMethodLiteralQuery

/-!
Step-by-step property definitions, setter effects, descriptor conversion and method calls. A slice concludes when all observations of that object have finished. The control syntax below admits no cross-slice reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodLiteral
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

def update (s : State) (k : Key) (v : V) : Option State := do
  let (.normal true,h) ← Objects.set (hooks s) s.heap home k v (.object home) 4 | none
  pure {s with heap:=h}

def Assigned (s : State) (k : Key) (v : V) (t : State) :=
  ∃ h, Set (hooks s) s.heap home k v (.object home) 4 (.normal true,h) ∧ t = {s with heap:=h}

theorem update_iff {s k v t} : update s k v = some t ↔ Assigned s k v t := by
  constructor
  · intro ok
    obtain ⟨⟨u,h⟩,write,done⟩ := unpack ok
    split at done <;> try contradiction
    rename_i e
    cases e
    cases done
    exact ⟨_,set_iff.mpr write,rfl⟩
  · rintro ⟨_,write,rfl⟩
    exact repack (set_iff.mp write) rfl

def extend (s : State) (o : Object) :=
  let (i,h) := s.heap.allocate o
  {s with heap:=h,other:=some i}

def descriptor (s : State) (k : Key) : Option State := do
  let o ← s.heap.node home
  let d ← o.own k
  pure (extend s (IntrinsicOwn.materialize 0 d))

def Materialized (s : State) (k : Key) (t : State) :=
  ∃ o d, s.heap.node home = some o ∧ o.own k = some d ∧
    t = extend s (IntrinsicOwn.materialize 0 d) ∧
    ∀ part, (IntrinsicOwn.materialize 0 d).own part.key =
      (IntrinsicOwn.contents d part).map Descriptor.fresh

theorem descriptor_iff {s k t} : descriptor s k = some t ↔ Materialized s k t := by
  constructor
  · intro ok
    obtain ⟨_,node,more⟩ := unpack ok
    obtain ⟨_,own,eq⟩ := unpack more
    cases eq
    exact ⟨_,_,node,own,rfl,IntrinsicOwn.materialized _ _⟩
  · rintro ⟨_,_,node,own,rfl,_⟩
    exact repack node (repack own rfl)

def child : Object := {prototype:=some home}

theorem allocated (s : State) (o : Object) :
    let t := extend s o
    t.other = some s.heap.nodes.length ∧ s.heap.node s.heap.nodes.length = none ∧
      t.heap.node s.heap.nodes.length = some o :=
  ⟨rfl,s.heap.allocate_fresh o,s.heap.node_allocate o⟩

inductive Command where
  | define (k : Key) (d : Definition)
  | test (whereAt : Site) (k : Key) (q : Query) (expected : V)
  | assign (k : Key) (v : V)
  | descriptor (k : Key)
  | inherit
  deriving Lean.ToExpr

abbrev Slice := List Command

def step (s : State) : Command → Option State
  | .define k d => install s k d
  | .test i k q x => check s i k q x
  | .assign k v => update s k v
  | .descriptor k => descriptor s k
  | .inherit => some (extend s child)

def Effect (s t : State) : Command → Prop
  | .define k d => Installed s k d t
  | .test i k q x => Inspects s i k q x t
  | .assign k v => Assigned s k v t
  | .descriptor k => Materialized s k t
  | .inherit => t = extend s child ∧ s.heap.node s.heap.nodes.length = none ∧
      t.heap.node s.heap.nodes.length = some child

theorem step_iff {s t c} : step s c = some t ↔ Effect s t c := by
  cases c with
  | define => exact install_iff
  | test => exact check_iff
  | assign => exact update_iff
  | descriptor => exact descriptor_iff
  | inherit =>
    constructor
    · intro ok
      cases ok
      exact ⟨rfl,(allocated s child).2⟩
    · rintro ⟨rfl,_⟩;rfl

def execute (s : State) : Slice → Option State
  | [] => some s
  | c::cs => (step s c).bind fun t => execute t cs

inductive Steps : State → Slice → State → Prop
  | done : Steps s [] s
  | more : Effect s t c → Steps t cs u → Steps s (c::cs) u

theorem execute_iff {s xs t} : execute s xs = some t ↔ Steps s xs t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons x xs ih =>
    constructor
    · intro ok
      obtain ⟨_,head,tail⟩ := unpack ok
      exact .more (step_iff.mp head) (ih.mp tail)
    · intro ok
      cases ok with
      | more head tail => exact repack (step_iff.mpr head) (ih.mpr tail)

def checkAll : List Slice → Bool
  | [] => true
  | x::xs => (execute start x).isSome && checkAll xs

inductive All : List Slice → Prop
  | done : All []
  | more : Steps start x t → All xs → All (x::xs)

theorem all_iff {xs} : checkAll xs = true ↔ All xs := by
  induction xs with
  | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
  | cons x xs ih =>
    constructor
    · intro ok
      obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp ok
      cases run : execute start x with
      | none => rw [run] at one;cases one
      | some t => exact .more (execute_iff.mp run) (ih.mp tail)
    · intro ok
      cases ok with
      | more head tail =>
        exact Bool.and_eq_true_iff.mpr ⟨congrArg Option.isSome (execute_iff.mpr head),ih.mpr tail⟩

end JsProof.Test262.SmMethodLiteral
