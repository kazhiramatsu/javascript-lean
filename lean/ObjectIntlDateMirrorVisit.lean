import ObjectIntlDateMirrorPair

/-!
Three property-name iterations. Each row allocates two distinct errors with a fresh Date between them. Quantify over each clock reading independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateMirror
open DateReceiver (Method methods)
open NumericAbrupt (Ready)
open Options (ascii)

def schedule := methods.flatMap fun m => issues.map fun i => (m,i)

inductive Visits (r : Registry) (proto : ObjectId) : List (Method × Issue) → Realm → Prop where
  | done : Ready w.heap → Visits r proto [] w
  | next :
      (∀ clock, Pair r m p w proto clock) →
      (∀ clock, Visits r proto xs (raise (dated (raise w p.error) proto clock) p.error)) →
      Visits r proto ((m,p)::xs) w

theorem visits {r : Registry} (missing : ¬ r.has (ascii "invalid")) (proto xs)
    {w} (ready : Ready (Dates.World.heap w)) : Visits r proto xs w := by
  induction xs generalizing w with
  | nil => exact .done ready
  | cons x xs ih =>
    obtain ⟨m,p⟩ := x
    have made := pair (early missing p) ready m proto
    exact .next made (fun clock => ih (made clock).caughtLast.keep)

theorem complete {r : Registry} (missing : ¬ r.has (ascii "invalid")) (proto) :
    Visits r proto schedule initial := visits missing _ _ NumericAbrupt.ready

end JsProof.Objects.Intl.DateMirror
