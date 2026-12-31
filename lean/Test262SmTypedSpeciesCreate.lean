import Test262SmTypedSpeciesRealm
import Test262TypedSliceCastWindow

/-!
Species creation uses the same source and result projections before and after construction. Nonempty slices reload the source. Invalid selections skip construction and propagate the original TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSpecies
open Objects
open Values (Datum Number Text)
open GeneratorMeta (V key num flag ascii unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (Arguments Produced big)
open ByteConversions (Column atIndex)
open TypedSpecies (Memory Changed call selection symbol customId sourceBuffer outputBuffer resultId)
open TypedSpeciesDefault (fresh fresh_length)
open SpeciesConstructor (Selected ctorKey)

open TypedArrays.Window (Request Span Invoked)
open TypedSetCopy (Pair slots load)

def src (e : Element) (n : Nat) : Witness :=
  ⟨0,⟨e,sourceBuffer,0,some n⟩,.live (n*e.bytes)⟩

theorem length (e : Element) (n : Nat) : (src e n).length = some n :=
  fresh_length e n

def ops (b : Binding) (a r : Witness) (args : Arguments) :=
  { TypedSpeciesDefault.returned b.ctor args r (output b) with
    slots:=fun _ => slots a r
    load:=fun _ => load a r }

variable {e k : Element} {a r : Witness} {n m : Nat} {b : Binding} {args : Arguments}

theorem separate (e k : Element) (n m : Nat) :
    Pair (src e n) (fresh k m) n m :=
  TypedSetCopy.pair (show 0 ≠ resultId by decide)
    (fun same => False.elim ((show sourceBuffer ≠ outputBuffer by decide) same))
    (length _ _) (fresh_length _ _)

theorem produced (choice : b.choice = .normal b.ctor) (name : a.id = 0)
    (pair : Pair a r n m) (enough : args.minimum ≤ m) (same : big r.view.element = big a.view.element) :
    Produced (ops b a r args) a args (assigned b) (.normal r,ending b) := by
  refine .normal (a:=b.ctor) (t:=after b) ?_ (.normal (a:=.object r.id) (t:=ending b) ?_ ?_)
  · change Selected selection (assigned b) a.id _
    rw [name,←choice]
    exact (installed b).selected
  · change (if b.ctor = b.ctor ∧ args = args then _ else _) = _
    rw [ite_eq_left ⟨rfl,rfl⟩]
    rfl
  · exact Prod.ext (TypedArrays.Species.validated.mpr
      ⟨TypedSliceCast.validated pair.target,⟨⟨m,pair.target.size,enough⟩,same⟩⟩) rfl

theorem rejected (wrong : b.choice = .typeError) (name : a.id = 0) :
    Produced (ops b a r args) a args (assigned b) (.typeError,after b) := by
  apply Outcome.Follows.typeError
  change Selected selection (assigned b) a.id _
  rw [name,←wrong]
  exact (installed b).selected

theorem invoked {s : Span} (choice : b.choice = .normal b.ctor) (name : a.id = 0)
    (pair : Pair a r n s.count) (same : big r.view.element = big a.view.element)
    (bounded : s.finish ≤ n) (nonempty : 0 < s.count) :
    Invoked (ops b a r (.size s.count)) a s (assigned b)
      (.normal (.copy r a s.first s.count),ending b) := by
  refine .normal (produced choice name pair (Nat.le_refl _) same) ⟨?_,rfl⟩
  have eq : TypedArrays.Window.reload (load a r) a = a := by
    rw [TypedArrays.Window.reload,TypedArrays.witness,pair.source.current]
  have refetched : (TypedArrays.Window.reload (load a r) a).length = some n :=
    Eq.trans (congrArg Witness.length eq) pair.source.size
  have run := TypedArrays.Window.Refreshed.bytes (result:=r) (span:=s) nonempty refetched
  rw [eq,Nat.min_eq_left bounded] at run
  exact run

def query (i : Nat) : Request := ⟨.slice,num i,.undef⟩
def sub (n i : Nat) : Span := ⟨min n i,n,false⟩

theorem converted (e : Element) (n i : Nat) :
    TypedWindow.evaluate .absent n false (query i) =
      some (.normal (sub n i),TypedWindow.initial) ↔
    TypedArrays.Window.Prepared (TypedWindow.ops .absent) (src e n) (query i)
      TypedWindow.initial (.normal (sub n i),TypedWindow.initial) := by
  rw [← TypedArrays.Window.prepared_iff,TypedArrays.Window.prepare,
    TypedArrays.Window.ordinary_length _ (length e n)]
  exact Iff.rfl

end JsProof.Test262.SmTypedSpecies
