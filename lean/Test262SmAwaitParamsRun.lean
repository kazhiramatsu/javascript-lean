import Test262SmAwaitParamsRead

/-!
Projected evaluation for declaration, lexical initializer or top-level async arrow. Each attempt allocates one observed object, either a fresh closure or a caught SyntaxError. Hidden allocations and auxiliary helper objects have no references in this projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAwaitParams
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

/-- Location of the generated f binding, projected just before the caller returns. -/
inductive Location where
  | anonymous | evalLexical | caller | global
  deriving DecidableEq

def location (direct strict : Bool) : Form → Location
  | .expression => .anonymous
  | .binding => .evalLexical
  | .declaration => if strict then .evalLexical else if direct then .caller else .global

structure Store where
  heap : World
  global : Option ObjectId

def initial : Store := ⟨HarnessSelf.initial,none⟩

def Store.Ready (s : Store) := SmCaught.Ready s.heap

/-- Only length, name and fresh identity are visible on generated functions.
No operation in this profile reads their internal prototype or invokes them. -/
def descriptor (c : Code) : Object :=
  {properties := GeneratorMeta.metadata (if c.form = .expression then "" else "f") 0}

def Store.install (s : Store) (d strict : Bool) (c : Code) : Store :=
  ⟨(s.heap.allocate (descriptor c)).2,
    if location d strict c.form = .global then some s.heap.nodes.length else s.global⟩

def Store.advance (s : Store) (site : EvalResult.Site) (c : Code) : Store :=
  if c.valid then s.install site.direct (site.strict false) c
  else ⟨SmCaught.next s.heap,s.global⟩

def Store.result (s : Store) (c : Code) : EvalResult.Completion :=
  if c.form = .expression then .normal (.object s.heap.nodes.length) else .empty

abbrev Reader := Text → Option Code

def decodeFor (read : Reader) (s : Text) : Option (EvalResult.Decoded Code) := do
  let c ← read s
  if c.valid then pure (.body false c) else pure .syntaxError

def engine (read : Reader) : EvalResult.Engine Code Store where
  parse := decodeFor read
  eval d strict c s := some (s.result c, s.install d strict c)

theorem closed (read source site s) :
    EvalResult.perform (engine read) false site (.primitive (.text source)) s = none := rfl

theorem unknown {read : Reader} {source} (bad : read source = none) (site s) :
    EvalResult.perform (engine read) true site (.primitive (.text source)) s = none := by
  have no : (engine read).parse source = none := by
    simp only [engine,decodeFor,bad,Option.bind_eq_bind,Option.bind_none]
  unfold EvalResult.perform
  simp only [EvalResult.asText]
  change ((engine read).parse source >>= _) = none
  rw [no];rfl

theorem Store.Ready.after {s : Store} (ok : s.Ready) (site c) : (s.advance site c).Ready := by
  unfold Store.advance
  split
  · exact Heap.allocate_preserves ok (descriptor c)
  · exact SmCaught.Ready.after ok

theorem Store.size (s : Store) (site c) :
    (s.advance site c).heap.nodes.length = s.heap.nodes.length+1 := by
  unfold Store.advance
  split <;> simp only [Store.install,SmCaught.next,Heap.allocate,List.length_append,
    List.length_cons,List.length_nil]

theorem Store.retains (s : Store) (site c) (old : s.heap.node i = some v) :
    (s.advance site c).heap.node i = some v := by
  unfold Store.advance
  split
  · exact Heap.allocate_preserves old (descriptor c)
  · exact Heap.allocate_preserves old SmCaught.syntaxObject

theorem Store.direct (s : Store) (strict c) :
    (s.advance ⟨strict,true⟩ c).global = s.global := by
  unfold Store.advance
  split
  · cases c with
    | mk form goal => cases form <;> cases strict <;> rfl
  · rfl

theorem Store.indirect (s : Store) (strict : Bool) (c : Code) (ok : c.valid = true)
    (declared : c.form = .declaration) :
    (s.advance ⟨strict,false⟩ c).global = some s.heap.nodes.length ∧
    (s.advance ⟨strict,false⟩ c).heap.node s.heap.nodes.length = some (descriptor c) := by
  rw [Store.advance,ite_eq_left ok]
  exact ⟨by simp only [Store.install,declared];rfl,s.heap.node_allocate _⟩

inductive Checked (read : Reader) (x : Input) (site : EvalResult.Site) (s : Store) : Prop
  | normal (expect : x.normal = true) (legal : Legal false false x.code.goal)
      (call : EvalResult.Performs (engine read) true site (.primitive (.text x.source)) s
        (EvalResult.transfer (s.result x.code)) (s.advance site x.code))
      (fresh : s.heap.node s.heap.nodes.length = none)
      (closure : (s.advance site x.code).heap.node s.heap.nodes.length =
        some (descriptor x.code)) : Checked read x site s
  | caught (expect : x.normal = false) (forbidden : ¬Legal false false x.code.goal)
      (call : EvalResult.Performs (engine read) true site (.primitive (.text x.source)) s
        .syntaxError s)
      (assertion : SmCaught.Checked s.heap (s.advance site x.code).heap) :
      Checked read x site s

theorem checked_iff {read : Reader} {x : Input} {s : Store} (ready : s.Ready)
    (parsed : read x.source = some x.code) (site) :
    Checked read x site s ↔ x.code.valid = x.normal := by
  constructor
  · intro ok
    cases ok with
    | normal expected legal => exact (valid_iff.mpr legal).trans expected.symm
    | caught expected bad => exact (invalid_iff.mpr bad).trans expected.symm
  · intro same
    cases expect : x.normal with
    | false =>
      have bad := same.trans expect
      refine .caught expect (invalid_iff.mp bad) (.invalid (text:=x.source) rfl rfl ?_) ?_
      · simp only [engine,decodeFor,parsed,Option.bind_eq_bind,Option.bind_some,bad,
          Bool.false_eq_true,↓reduceIte];rfl
      · rw [Store.advance,ite_eq_right (Bool.eq_false_iff.mp bad)]
        exact SmCaught.Ready.caught ready
    | true =>
      have good := same.trans expect
      refine .normal expect (valid_iff.mp good)
        (.complete (text:=x.source) (directive:=false) (body:=x.code) rfl rfl ?_ ?_)
        (s.heap.allocate_fresh (descriptor x.code)) ?_
      · simp only [engine,decodeFor,parsed,Option.bind_eq_bind,Option.bind_some,good,↓reduceIte];rfl
      · rw [Store.advance,ite_eq_left good];rfl
      · rw [Store.advance,ite_eq_left good];exact s.heap.node_allocate _

end JsProof.Test262.SmAwaitParams
