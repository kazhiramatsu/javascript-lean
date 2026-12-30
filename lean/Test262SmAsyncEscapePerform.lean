import Test262SmAsyncEscapeGoal

/-!
Execute the rejected replacement first, catch its fresh SyntaxError, then evaluate the unescaped version directly. Successful declarations have only local or private eval bindings. They return empty, while the expression cases return the allocated object. No declared function body executes here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncEscape
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open GeneratorMeta (fn)

def Shape.closure : Shape → Object
  | .declaration | .initializer => fn 28 "f" 0
  | .arrow assign one => fn 28 (if assign then "x" else "") (if one then 1 else 0)
  | .method => fn 28 "x" 0

def Shape.slot : Shape → Option String
  | .declaration => some "f"
  | .initializer | .arrow true _ => some "x"
  | _ => none

def owner (i : ObjectId) : Object :=
  {prototype := some 0, properties := [(key "x",.fresh (.object (i+1)))]}

def Shape.install (h : World) : Shape → World
  | .method => ((h.allocate (owner h.nodes.length)).2.allocate Shape.method.closure).2
  | p => (h.allocate p.closure).2

def Shape.result (h : World) (p : Shape) : EvalResult.Completion :=
  if p.slot.isSome then .empty else .normal (.object h.nodes.length)

def engine : EvalResult.Engine Shape World where
  parse := decode
  eval direct _ p h := if direct then some (p.result h,p.install h) else none

theorem settings (h s strict) :
    EvalResult.perform engine false ⟨strict,true⟩ (.primitive (.text s)) h = none := rfl

theorem unaffected (p : Shape) (found : Heap.node h i = some o) :
    (p.install h).node i = some o := by
  cases p with
  | method => exact Heap.allocate_preserves (Heap.allocate_preserves found _) _
  | _ => exact Heap.allocate_preserves found _

theorem method_object (h : World) :
    let t := Shape.method.install h
    t.node (h.nodes.length+1) = some Shape.method.closure ∧
    Get TryCatch.calls t h.nodes.length (key "x") (.object h.nodes.length) 1
      (.normal (.object (h.nodes.length+1)),t) := by
  have n := h.node_allocate (owner h.nodes.length)
  refine ⟨?_,⟨_,.own (Heap.allocate_preserves n Shape.method.closure) rfl,.data⟩⟩
  have new := (h.allocate (owner h.nodes.length)).2.node_allocate Shape.method.closure
  simp only [Heap.allocate,List.length_append,List.length_cons,List.length_nil] at new
  exact new

def Rejection (strict : Bool) (s : Text) (h : World) :=
  EvalResult.Performs engine true ⟨strict,true⟩ (.primitive (.text s)) h .syntaxError h ∧
  SmCaught.Checked h (SmCaught.next h)

theorem rejected (ready : SmCaught.Ready h) (strict : Bool)
    (read : Parsed s g) (bad : Fails g) : Rejection strict s h :=
  ⟨.invalid (text:=s) rfl rfl (failed_iff.mpr ⟨_,read,bad⟩),ready.caught⟩

def Pair (strict : Bool) (s : Text) (h t : World) :=
  Paired s ∧ Rejection strict (replace s escaped) h ∧
  ∃ p, Parsed (replace s raw) (.uses true p) ∧
    EvalResult.Performs engine true ⟨strict,true⟩ (.primitive (.text (replace s raw)))
      (SmCaught.next h) (EvalResult.transfer (p.result (SmCaught.next h))) t ∧
    t = p.install (SmCaught.next h)

theorem escape_fails (p) : Fails (.uses false p) := by
  cases p with
  | declaration => exact .adjacentFunction
  | initializer => exact .adjacentInitializer
  | arrow => exact .nonHead
  | method => exact .adjacentMethod

theorem pair_runs (ready : SmCaught.Ready h) (strict) :
    checkPair s = true ↔ ∃ t, Pair strict s h t := by
  rw [pair_iff]
  constructor
  · intro both
    obtain ⟨p,positive,negative⟩ := both.2.2
    exact ⟨_,both,rejected ready strict negative (escape_fails p),p,positive,
      .complete (text:=replace s raw) rfl rfl (allowed positive) rfl,rfl⟩
  · rintro ⟨_,ok,_⟩;exact ok

theorem Pair.retains (ok : Pair strict s h t) (seen : h.node i = some o) :
    t.node i = some o := by
  obtain ⟨_,_,p,_,_,rfl⟩ := ok
  exact unaffected p (Heap.allocate_preserves seen _)

inductive Series (strict : Bool) : List Text → World → World → Prop
  | done : Series strict [] h h
  | next (head : Pair strict s h m) (tail : Series strict ss m t) :
      Series strict (s::ss) h t

theorem series_iff (ready : SmCaught.Ready h) (strict) :
    xs.all checkPair = true ↔ ∃ t, Series strict xs h t := by
  induction xs generalizing h with
  | nil => exact ⟨fun _ => ⟨h,.done⟩,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,pair_runs ready strict]
    constructor
    · rintro ⟨⟨m,head⟩,ok⟩
      obtain ⟨_,rest⟩ := (ih (head.retains ready)).mp ok
      exact ⟨_,.next head rest⟩
    · rintro ⟨_,run⟩
      cases run with
      | next head rest =>
        exact ⟨⟨_,head⟩,(ih (head.retains ready)).mpr ⟨_,rest⟩⟩

theorem Series.retains (ok : Series strict xs h t) (seen : h.node i = some o) :
    t.node i = some o := by
  induction ok with
  | done => exact seen
  | next head _ ih => exact ih (head.retains seen)

end JsProof.Test262.SmAsyncEscape
