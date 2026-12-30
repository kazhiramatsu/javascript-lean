import ObjectIteratorIndexedDrain
import Test262SmSuperOnceBase
import Test262SymbolIdentity

/-!
Dense arrays and rest parameters. Allocate populated own data properties, resolve the actual well-known symbol and next function, and run the indexed iterator to completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSpread
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open Objects.Iteration

def symbol : Key := .symbol Symbols.Constant.iterator.id
def layout : Indexed.Layout := ⟨0,4⟩
def arrayProto : Object := {prototype:=some 0, properties:=[(symbol,.data (.object 5) true false true),GeneratorMeta.hidden "values" (.object 5) true]}
def iteratorProto : Object := {prototype:=some 0,properties:=[GeneratorMeta.hidden "next" (.object 7) true]}
def iterator : Object := {prototype:=some 6}
def initial : Store := ⟨FunctionNew.start.nodes ++ [arrayProto,GeneratorMeta.fn 1 "values" 0,
  iteratorProto,GeneratorMeta.fn 1 "next" 0],()⟩

def array (h : Store) (args : List V) : Option (Nat × Store) := do
  let a ← Arrays.literal (some layout.array) (args.map some)
  pure (h.allocate a)

structure Allocated (h : Store) (args : List V) (i : Nat) (t : Store) : Prop where
  literal : ∃ a, Arrays.literal (some layout.array) (args.map some) = some a ∧
    h.allocate a = (i,t) ∧ t.node i = some a
  fresh : h.node i = none
  keep : ∀ j o, h.node j = some o → t.node j = some o

theorem array_iff {h xs i t} : array h xs = some (i,t) ↔ Allocated h xs i t := by
  constructor
  · intro ok
    obtain ⟨o,hit,done⟩ := unpack ok
    cases done
    exact ⟨⟨_,hit,rfl,h.node_allocate o⟩,h.allocate_fresh o,fun _ _ old => Heap.allocate_preserves old o⟩
  · intro ok
    obtain ⟨_,hit,eval,_⟩ := ok.literal
    exact repack hit (congrArg some eval)

def method (h : Store) (i : Nat) (k : Key) (f : Nat) :=
  match Indexed.read h i k with
  | some (.object g) => decide (g = f)
  | _ => false

theorem method_iff {h i k f} :
    method h i k f = true ↔ Indexed.read h i k = some (.object f) := by
  unfold method
  cases read : Indexed.read h i k with
  | none => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | some v =>
    cases v with
    | object j =>
      constructor
      · intro ok;cases (of_decide_eq_true ok : j = f);rfl
      · intro ok;cases ok;exact decide_eq_true rfl
    | _ => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩

def start (h : Store) (i : Nat) := Indexed.start (h.allocate iterator).2 i .value
def spread (h : Store) (i n : Nat) : Option (List V × Indexed.World Unit) := do
  guard (method h i symbol 5)
  guard (method (h.allocate iterator).2 h.nodes.length (key "next") 7)
  Indexed.collect (Indexed.plain layout) (n+1) (start h i)

structure Spread (h : Store) (i n : Nat) (xs : List V) (t : Indexed.World Unit) : Prop where
  values : Indexed.read h i symbol = some (.object 5)
  next : Indexed.read (h.allocate iterator).2 h.nodes.length (key "next") = some (.object 7)
  steps : Indexed.Collected (Indexed.plain layout) (start h i) xs t
  enough : xs.length < n+1

theorem spread_iff {h i n xs t} : spread h i n = some (xs,t) ↔ Spread h i n xs t := by
  constructor
  · intro ok
    obtain ⟨_,values,ok⟩ := unpack ok
    obtain ⟨_,next,ok⟩ := unpack ok
    obtain ⟨steps,small⟩ := Indexed.collect_iff.mp ok
    exact ⟨method_iff.mp (guarded values),method_iff.mp (guarded next),steps,small⟩
  · intro ok
    refine repack (x:=()) ?_ ?_
    · rw [method_iff.mpr ok.values];rfl
    refine repack (x:=()) ?_ (Indexed.collect_iff.mpr ⟨ok.steps,ok.enough⟩)
    rw [method_iff.mpr ok.next];rfl

theorem Spread.gets {h i n xs t} (s : Spread h i n xs t) (c : Calls Unit) :
    Get c h i symbol (.object i) h.nodes.length (.normal (.object 5),h) ∧
    let p := (h.allocate iterator).2
    h.node h.nodes.length = none ∧ p.node h.nodes.length = some iterator ∧
    Get c p h.nodes.length (key "next") (.object h.nodes.length) p.nodes.length (.normal (.object 7),p) :=
  ⟨Indexed.get_data s.values c,h.allocate_fresh iterator,h.node_allocate iterator,Indexed.get_data s.next c⟩

theorem live (t : Indexed.World Unit) (v : V) :
    let r := Indexed.emit layout t v false
    Indexed.read r.2.heap r.1 IteratorResult.doneKey ≠ some (.primitive (.flag true)) := by
  intro r hit
  have size : 1 ≤ r.2.heap.nodes.length := by
    change 1 ≤ (t.heap.nodes ++ [_]).length
    rw [List.length_append]
    exact Nat.le_add_left 1 _
  have no := (((Indexed.emitted layout t v false).2.reads deny).2.mono size)
  cases (get_iff.mp no).symm.trans (get_iff.mp (Indexed.get_data hit deny))

theorem Spread.done {h i n xs t} (s : Spread h i n xs t) : t.cursor.source = none := by
  have last : ∀ w ys z, Indexed.Collected (Indexed.plain (S:=Unit) layout) w ys z →
      z.cursor.source = none := by
    intro w ys z run
    induction run with
    | more _ _ _ _ ih => exact ih
    | stop step last =>
      cases step with
      | completed endState => exact endState
      | exhausted => rfl
      | @emit _ _ _ v t _ _ _ _ _ => exact (live t v last).elim
  exact last _ _ _ s.steps

end JsProof.Test262.SmSuperSpread
