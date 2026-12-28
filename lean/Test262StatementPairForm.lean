import Test262StatementPairDeclare

/-!
ES2025 §§14.3 and 15.7. Lexical declarations consume reserved bindings. An empty class creates a pair of fresh linked objects. No computed names, elements, inheritance or user constructors are admitted here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPair
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)

def ctor (p : ObjectId) :=
  GeneratorMeta.fn 1 "C" 0 [GeneratorMeta.link p false]

def makeClass (h : Store) :=
  let (p,t) := h.allocate (FunctionNew.ordinaryPrototype (h.nodes.length+1))
  t.allocate (ctor p)

theorem class_link (h : Store) :
    let (i,t) := makeClass h
    let p := h.nodes.length
    i = p+1 ∧ h.node p = none ∧ h.node i = none ∧
      t.node p = some (FunctionNew.ordinaryPrototype i) ∧ t.node i = some (ctor p) ∧
      (ctor p).own (key "prototype") = some (.data (.object p) false false false) ∧
      (∀ j o, h.node j = some o → t.node j = some o) := by
  let p := h.nodes.length
  let o := FunctionNew.ordinaryPrototype (p+1)
  let t := (h.allocate o).2
  have length : t.nodes.length = p+1 := by
    change (h.nodes ++ [o]).length = _
    rw [List.length_append]
    rfl
  have isNew : h.node t.nodes.length = none := by
    cases hit : h.node t.nodes.length with
    | none => rfl
    | some =>
      have kept := Heap.allocate_preserves hit o
      exact nomatch (t.allocate_fresh (ctor p)).symm.trans kept
  refine ⟨length,h.allocate_fresh o,isNew,?_,t.node_allocate (ctor p),rfl,
    fun _ _ prior => Heap.allocate_preserves (Heap.allocate_preserves prior o) (ctor p)⟩
  change (t.allocate (ctor p)).2.node p = some (FunctionNew.ordinaryPrototype t.nodes.length)
  rw [length]
  exact Heap.allocate_preserves (h.node_allocate o) (ctor p)

/-- The class body has its own constant C. Its declaration initializes
a distinct mutable C after the class object has been produced. -/
def enterClass (g : Env) := g.push (key "C") ⟨none,false⟩

def introduction (s : Frame) : Option Frame := do
  let inner := enterClass s.env
  let (i,h) := makeClass s.heap
  let _ ← inner.initialize (key "C") (.object i)
  pure {s with heap := h, env := ← s.env.initialize (key "C") (.object i)}

theorem introduced {s t} (ok : introduction s = some t) :
    let (i,h) := makeClass s.heap
    t.heap = h ∧ s.env.initialize (key "C") (.object i) = some t.env ∧
    ∃ inside, (enterClass s.env).initialize (key "C") (.object i) = some inside ∧
      ∀ g, inside.read g (key "C") = some (.object i) ∧
        ∀ v, inside.assign g (key "C") v = none := by
  obtain ⟨_,a,r⟩ := unpack ok
  obtain ⟨_,b,r⟩ := unpack r
  cases r
  refine ⟨rfl,b,_,a,?_⟩
  rw [enterClass,Objects.TopLevel.initialize_head] at a
  cases a
  exact fun g => ⟨Objects.TopLevel.read_head ..,Objects.TopLevel.immutable _ _ _ _⟩

def group (s : Frame) (n : Nat) : Option Frame := do
  let a ← s.env.initialize (key "a") .undef
  let b ← a.initialize (key "b") (num n)
  pure {s with env := ← b.initialize (key "c") .undef}

theorem initialized {e u : Env} {k v} (ok : e.initialize k v = some u) :
    ∃ w, u = e.push k ⟨some v,w⟩ := by
  unfold Objects.TopLevel.Env.initialize at ok
  cases hit : Objects.TopLevel.find k e.locals with
  | none => rw [hit] at ok; cases ok
  | some cell =>
    obtain ⟨slot,w⟩ := cell
    rw [hit] at ok
    cases slot with
    | none => cases ok; exact ⟨w,rfl⟩
    | some => cases ok

theorem grouped {s t n} (ok : group s n = some t) :
    t.heap = s.heap ∧ t.env.target = s.env.target ∧ ∀ goal,
      t.env.read goal (key "a") = some .undef ∧ t.env.read goal (key "b") = some (num n) ∧
      t.env.read goal (key "c") = some .undef := by
  obtain ⟨a,h₁,r⟩ := unpack ok
  obtain ⟨b,h₂,r⟩ := unpack r
  obtain ⟨c,h₃,r⟩ := unpack r
  cases r
  obtain ⟨_,rfl⟩ := initialized h₁
  obtain ⟨_,rfl⟩ := initialized h₂
  obtain ⟨_,rfl⟩ := initialized h₃
  exact ⟨rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩

end JsProof.Test262.StatementPair
