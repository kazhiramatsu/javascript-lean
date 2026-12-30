import ObjectLiteralProtocolFallback

/-! Connect every legal matrix iteration to replacement dispatch.
The string and functional branches use the same primitive lookup.
The regexp branch obtains the inherited @@replace property on the
receiver used by the completed RegExpBuiltinExec derivation. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralProtocol
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open LiteralCursor (heap)
open LiteralMatrix (Source)
open Strings.Protocol (Input Edition)
open LiteralCallback (trace)
open LiteralMatrix (world Row Query Program Loop)
open Replacement (Dispatched)

structure Compared (id : ObjectId) (r : Row) (miss : Bool) (c : Query)
    (h t : Heap Unit) : Prop where
  iteration : LiteralMatrix.Compared id r miss c h t
  results : ∃ out,
    Dispatched .es2025 (literal id r.body) (all c.subject c.search (text r.name)) h
      ⟨.normal out,h,[]⟩ ∧
    Dispatched .es2025 (literal id r.body) (all c.subject c.search (.object id)) h
      (trace h c.subject c.search out) ∧
    Protocol.Executed .es2025 (direct c.search) (plain c.subject r.name) h
      (.normal (some (text out)),t) ∧
    (miss = true → out = c.subject)

theorem compared {id : Nat} {r : Row} {c : Query} {miss : Bool} {xs : List Object}
    (ready : LiteralMatrix.Ready r) (safe : LiteralMatrix.Checked miss c)
    (node : (world xs).node id = some LiteralCursor.function) :
    ∃ ys, Compared id r miss c (world xs) (world ys) := by
  obtain ⟨ys,done⟩ := LiteralMatrix.compared node ready safe
  obtain ⟨a,b,expected,one,two,three,va,_,_,oneEq,twoEq,same⟩ := done.results
  subst a b
  have key : Text.Representable r.name := by
    rw [ready.paired]
    exact LiteralCallback.template_size ready.body (by decide)
  have src := safe.input.allowed (by decide)
  have pat := safe.search.allowed (by decide)
  exact ⟨ys,done,expected,expanded id r.body _ src pat key va one,called src pat two,
    forwarded three,same⟩

def Coverage (p : LiteralMatrix.Program) :=
  ∀ g ∈ p.groups, ∀ r ∈ p.rows, ∀ c ∈ g.inputs, ∀ xs id,
    (world xs).node id = some LiteralCursor.function →
    ∃ ys, Compared id r g.miss c (world xs) (world ys)

theorem coverage {p : LiteralMatrix.Program} (ok : p.valid = true) : Coverage p := by
  obtain ⟨rows,groups⟩ := Bool.and_eq_true_iff.mp ok
  intro g hg r hr c hc xs id node
  have valid := LiteralMatrix.accepted groups hg
  exact compared ((LiteralMatrix.registration rows).each r hr)
    (LiteralMatrix.checked (LiteralMatrix.accepted (test := Query.valid g.miss) valid hc)) node

end JsProof.Objects.LiteralProtocol
