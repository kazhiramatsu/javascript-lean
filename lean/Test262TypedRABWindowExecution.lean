import Test262TypedRABWindowBytes

/-!
Every success includes conversion, constructor lookup, construction,
the storage operation, and a sequential read of the actual result bytes.
The error judgment identifies validation versus an abrupt constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open TypedArrays.Window (Method Span)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected normalize emitted cells)
open IteratorStable (Module Action Part Grammar)
open KeyedTable.Read (take text word datum Reader number)
open IteratorResize.Read (nat name throwing)
open TypedSpeciesDefault (fresh)

open TypedArrays.Window (Prepared Copied)
open TypedRABCallback (validated Creates home selected choose)
open TypedArrays.Region (Constructed Fault)
open TypedSpecies (resultId)

def Choice (derived : Bool) :=
  SpeciesConstructor.Selected TypedSpecies.selection (home derived) 0
    (.normal 2,selected derived) ∧
  (selected derived).extra.calls = [⟨15,.object 2,[]⟩]

def Construct (r : Region) (a : Span) (e : Element) (b : Block) : Method → Prop
  | .slice =>
    validated (r.record e b) = .normal (r.record e b) ∧
    (∀ derived, Choice derived ∧ Creates (r.record e b) a.count derived) ∧
    Refetch r a e b ∧
    Copied (r.record e b) (fresh e a.count) a b.data (output r a e b .slice).data ∧
    (∀ i, (output r a e b .slice).data 0 i = b.data 0 i) ∧
    (output r a e b .slice).resizable = false
  | .subarray =>
    let t := sub r a
    a.arguments (r.view e) .subarray = arguments t e ∧
    Constructed (input t e b) resultId () (.ok (target t e b),()) ∧
    a.alias (r.record e b) resultId = target t e b ∧
    (∀ derived, Choice derived ∧ Shares r a e b derived) ∧
    (output r a e b .subarray).witness.view.buffer = (r.view e).buffer ∧
    (output r a e b .subarray).resizable = true

structure Performed (q : Query) (r : Region) (s : Buffer)
    (e : Element) (le : Bool) (b : Block) : Prop where
  prepared : Prepared ops (r.record e b) (request q) initial
    (.normal (cut q r s),initial)
  native : Construct r (cut q r s) e b q.method
  result : Equal (output r (cut q r s) e b q.method) le q.want

def Rejected (q : Query) (r : Region) (s : Buffer) (e : Element) (b : Block) : Prop :=
  let a := cut q r s
  match q.method with
  | .slice => s.size < r.endPos ∧ validated (r.record e b) = .typeError ∧
      Prepared ops (r.record e b) (request q) initial (.typeError,initial)
  | .subarray =>
    let t := sub r a
    Prepared ops (r.record e b) (request q) initial (.normal a,initial) ∧
    (∀ derived, Choice derived) ∧ a.arguments (r.view e) .subarray = arguments t e ∧
    ∃ why : Fault, why.error = .rangeError ∧
      Constructed (input t e b) resultId () (.error why,())

variable {s : Buffer} {r : Region} {e : Element} {le : Bool} {b : Block}
  {q : Query} {vs : Views}

theorem performed (image : Image e le s b)
    (ok : q.check r s (format e).big = true) : Performed q r s e le b := by
  have ready := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have live : q.method = Method.slice → (r.length s.size).isSome = true := by
    intro isSlice
    rw [isSlice] at ready
    exact ready
  refine ⟨captured image live,?_,equal_values image ok⟩
  cases method : q.method with
  | slice =>
    have valid := live method
    have size : ∃ n, (r.record e b).length = some n := by
      rw [IteratorResize.measured image]
      cases len : r.length s.size with
      | none => rw [len] at valid;cases valid
      | some n => exact ⟨n,rfl⟩
    obtain ⟨_,len⟩ := size
    have move := copied r (cut q r s) e b
    exact ⟨TypedSpeciesDefault.valid_result len,
      fun d => ⟨choose d,TypedRABCallback.creates _ _ d⟩,refetched image valid,
      move,move.preserves,rfl⟩
  | subarray =>
    rw [method] at ready
    have size := of_decide_eq_true ready
    exact ⟨nativeArguments _ _ _,issued image size,aliases _ _ _ _,
      fun d => ⟨choose d,shares image size d⟩,rfl,rfl⟩

theorem rejected (image : Image e le s b) (use : q.use = .raises)
    (ok : test vs s q = true) : Rejected q (vs.get q.view) s e b := by
  have failed := accepted ok false
  rw [Query.accept,use] at failed
  dsimp only [Rejected] at failed ⊢
  cases method : q.method with
  | slice =>
    rw [method] at failed
    have off : (vs.get q.view).length s.size = none := by
      cases miss : (vs.get q.view).length s.size with
      | none => rfl
      | some => rw [miss] at failed;cases failed
    obtain ⟨lt,check⟩ := TypedRABStable.invalid image off
    refine ⟨lt,check,.invalid ?_⟩
    change TypedArrays.Window.snapshot _ q.method = none
    rw [method,TypedArrays.Window.snapshot,IteratorResize.measured image,off]
  | subarray =>
    rw [method] at failed
    let r := vs.get q.view
    have off : (sub r (cut q r s)).length s.size = none := by
      change ((sub r (cut q r s)).length s.size).isNone = true at failed
      cases miss : (sub r (cut q r s)).length s.size with
      | none => rfl
      | some => rw [miss] at failed;cases failed
    exact ⟨captured image (by rw [method];intro no;cases no),choose,nativeArguments _ _ _,
      outside image off⟩
end JsProof.Test262.TypedRABWindow
