import Test262TypedRABViewsSyntax

/-!
Direct typed iterator creation after resize. For an invalid view the
method fails before any enclosing Array.from call. For a live view the
new iterator starts at zero and the existing read-only trace produces
all values, keys or pairs and then the done result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABViews
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open IteratorResize (Buffer Image Region Name owner extent Trace iterator layout HeapState)
open IteratorRegrow (Views)
open IteratorStable (Setup Action Engine Grammar Part)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site name throwing)
open TypedRABIterator.Read (direct)
open IteratorRegrow.Read (fromTokens)
open TypedRABIterator (Started create)
open IteratorRegrow (rows)

def program (views : Views) (k : Shape) : IteratorRegrow.Program :=
  ⟨k,0,views,[]⟩

def accept (k : Shape) (views : Views) (s : Buffer) (q : Query) :=
  match q.expected with
  | .raised _ => decide (s.size < (views.get q.view).endPos)
  | .normal xs => decide ((views.get q.view).endPos ≤ s.size) &&
    IteratorRegrow.compare (program views k) s q.view xs

def test (k : Shape) (views : Views) (s : Buffer) (q : Query) :=
  decide (k = q.kind) && accept k views s q

def Skipped (x : Objects.Completion IteratorIndexed.State) :=
  ∀ h : HeapState, ∀ f : IteratorIndexed.State → HeapState → Option (Outcome _ V),
    Outcome.bind (x,h) f = some (.typeError,h)

structure Rejected (r : Region) (e : Element) (b : Block) (k : Shape)
    (wrapped : Bool) : Prop where
  lookup : ∀ d, Get StringScripts.getter (TypedRABIterator.table d) 0
    (IteratorResize.method k).property (.object 0) 4
    (.normal (.object (TypedRABIterator.functionId k)),TypedRABIterator.table d)
  failed : create r e b k = .typeError
  skipped : wrapped = true → Skipped (create r e b k)

structure Collected (r : Region) (e : Element) (le : Bool) (s : Buffer)
    (b : Block) (k : Shape) (xs : List Nat) : Prop where
  issued : Started r e b k
  read : ∃ z, Trace e le ⟨r,k,none⟩ {memory:=s} b (iterator k).active z b ∧
    z.1 = .complete ∧ z.2.rev.reverse = rows k 0 xs
  result : ∀ h : HeapState, ∃ u t, Dense.Result h (some layout.array) (xs.map Indexed.number) u t

def Observed (k : Shape) (r : Region) (e : Element) (le : Bool)
    (s : Buffer) (b : Block) : Expected → Prop
  | .raised wrapped => Rejected r e b k wrapped
  | .normal xs => Collected r e le s b k xs

structure Inspected (k : Shape) (vs : Views) (e : Element) (le : Bool) (s : Buffer)
    (b : Block) (q : Query) : Prop where
  image : Image e le s b
  kind : k = q.kind
  observed : Observed k (vs.get q.view) e le s b q.expected

variable {k : Shape} {vs : Views} {q : Query} {s : Buffer} {b : Block}
  {e : Element} {le : Bool} {r : Region} {p : Script}

theorem rejected (image : Image e le s b) (short : s.size < r.endPos)
    (k : Shape) (wrapped : Bool) : Rejected r e b k wrapped := by
  have bad := TypedRABIterator.invalid image (Nat.not_le_of_gt short) k
  refine ⟨fun d => TypedRABIterator.lookup d k,bad,?_⟩
  intro _
  rw [bad]
  exact fun _ _ => rfl

theorem inspected (image : Image e le s b) (ok : test k vs s q = true) :
    Inspected k vs e le s b q := by
  obtain ⟨kind,success⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨image,of_decide_eq_true kind,?_⟩
  rw [accept] at success
  cases eq : q.expected with
  | raised wrapped =>
    rw [eq] at success
    exact rejected image (of_decide_eq_true success) k wrapped
  | normal xs =>
    rw [eq] at success
    obtain ⟨inside,reads⟩ := Bool.and_eq_true_iff.mp success
    have saved := IteratorRegrow.collected image reads
    exact ⟨TypedRABIterator.started image (of_decide_eq_true inside) k,saved.read,saved.result⟩

def engine (k : Shape) (vs : Views) : Engine Query :=
  ⟨test k vs,Inspected k vs,fun image ok => inspected image ok⟩

def Script.both (p : Script) := p.body.passes (engine p.kind p.body.setup.views)

def Passed (p : Script) := IteratorStable.Executed p.body (engine p.kind p.body.setup.views)

theorem sound (ok : p.both = true) : Passed p := IteratorStable.executes ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (source : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,source,sound checked⟩
end JsProof.Test262.TypedRABViews
