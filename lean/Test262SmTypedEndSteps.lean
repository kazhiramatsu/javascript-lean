import Test262SmTypedEndCut

/-!
Connect successful typed writes to each of three independent fresh traversals. No call is inferred from the final index. The completed branch explicitly executes the extra next and exposes its new result object. The other two branches have different indices and both require TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEnd
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedIterCore (projected bytes access Next start)
open IteratorIndexed (initial layout)
open SmTypedSeries (view)
open SmTypedClone (ValuesFit)
open SmTypedSet (bytesOf)

open Indexed (viewNext finish)
open SmTypedWalk (Seen Inspected)
open TypedArrays.Iter (Extends)

def cursor := start initial .value

def BeforeDone (s : Snapshot) (xs : Column) :=
  ∃ u, Open (Next cursor.id) layout (projected s .value) (TypedIterCore.bytes s) cursor.active
    (rows .value 0 xs) u ∧ u.cursor.index = xs.length ∧ u.cursor.source = some cursor.src ∧
    ∀ after, viewNext layout (detached (projected s .value)) after u = some .typeError

def AfterDone (s : Snapshot) (xs : Column) :=
  ∃ u, Trace (Next cursor.id) layout (projected s .value) (TypedIterCore.bytes s) cursor.active
    (rows .value 0 xs) u ∧
    Seen (Next cursor.id) layout (projected s .value) (TypedIterCore.bytes s) cursor.active
      (rows .value 0 xs) u ∧
    u.cursor.source = none ∧ Next cursor.id u.heap ∧
    ∀ after, viewNext layout (detached (projected s .value)) after u =
        some (.normal (finish layout u)) ∧
      (finish layout u).2.cursor.source = none ∧
      IteratorResult.Created u.heap layout.object .undef true (finish layout u).1
        (finish layout u).2.heap ∧
      Inspected layout (finish layout u) none

theorem before_done (contents : Holds wt le bs 0 (xs ++ ys))
    (size : wt.length = some (xs ++ ys).length)
    (bound : (xs ++ ys).length ≤ ArraySearch.limit) :
    BeforeDone ⟨wt,le,bs⟩ xs := by
  let s : Snapshot := ⟨wt,le,bs⟩
  have memory : ∀ i d, atIndex (xs ++ ys) i = some d → s.value (0+i) = .primitive d :=
    fun i d hit => contents i d hit
  have len : (projected s .value).length = some (cursor.active.cursor.index+(xs ++ ys).length) := by
    change wt.length = some (0+(xs ++ ys).length)
    rw [Nat.zero_add,size]
  have small : cursor.active.cursor.index + (xs ++ ys).length ≤ ArraySearch.limit := by
    change 0+(xs ++ ys).length ≤ ArraySearch.limit
    rw [Nat.zero_add];exact bound
  obtain ⟨u,cut⟩ := stop_after (p:=layout) (w:=cursor.active) xs ys
    (access .value) rfl len small (TypedIterCore.cells memory)
  have count (i) : (rows .value i xs).length = xs.length := by
    clear cut memory len small size bound contents
    induction xs generalizing i with
    | nil => rfl
    | cons _ _ ih => rw [rows,List.length_cons,ih,List.length_cons]
  refine ⟨u,cut,?_,cut.after.2.2.1,cut.interrupted⟩
  change u.cursor.index = xs.length
  have eq : u.cursor.index = 0 + (rows .value 0 xs).length := cut.after.2.2.2
  rw [eq,count,Nat.zero_add]

theorem after_done (contents : Holds wt le bs 0 xs)
    (size : wt.length = some xs.length) (small : xs.length ≤ 10) :
    AfterDone ⟨wt,le,bs⟩ xs := by
  obtain ⟨_,_,u,events,seen,done,extended⟩ :=
    SmTypedWalk.allSteps .value contents size small
  exact ⟨u,events,seen,done,access _ _ extended,fun _ => closed events _ _⟩

structure Scenario (e : Element) (x y : Datum) (le : Bool) (t : Bytes) : Prop where
  input : Initialized e x y le t
  receiver : (view e 2).view.buffer = bufferId
  opens : TypedRange.Lookup "values" (TypedIterCore.method .value) (config e 2) (live e 2)
  verified : TypedArrays.validate ((config e 2).store (live e 2)).slots
    ((config e 2).store (live e 2)).load target = .normal (view e 2)
  brand : IteratorObjects.accepts cursor.id (.object cursor.id) = true
  closed : AfterDone ⟨view e 2,le,t⟩ [x,y]
  lastValue : BeforeDone ⟨view e 2,le,t⟩ [x,y]
  firstValue : BeforeDone ⟨view e 2,le,t⟩ [x]

theorem scenario (a : Allocated e 2) (fit : ValuesFit e [x,y]) (le : Bool) :
    ∃ t, Scenario e x y le t := by
  obtain ⟨t,w⟩ := initialized a fit le
  exact ⟨t,w,a.backing,TypedIterCore.lookup .value (config e 2) (live e 2),(SmTypedSet.built _ (by decide)).made.validated,
    rfl,after_done w.stored a.length (show 2 ≤ 10 by decide),
    before_done (xs:=[x,y]) (ys:=[]) w.stored a.length (show 2 ≤ ArraySearch.limit by decide),
    before_done (xs:=[x]) (ys:=[y]) w.stored a.length (show 2 ≤ ArraySearch.limit by decide)⟩

end JsProof.Test262.SmTypedEnd
