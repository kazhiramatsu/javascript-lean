import Test262RegExpQuoteOrigin
import Test262RegExpPassageStrings

/-! Direct eval of a single delimited literal. The host receives
the exact generated string. A successful eval allocates a distinct
receiver whose pattern comes from the supplied literal parser. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpQuote
open Objects
open Values (Text)
open RegExpDisplay (Original)
open RegExpNameCreate (Source Compiler create Created created)
open RegExpTemplate (Frame)
open RegExpSweep (Input)
open RegExpQuotation (Implementation Admitted wrap)
open StringScripts (World)

variable {α : Type}

def parser (f : Family α) (m : Implementation α) : Compiler :=
  fun text flags => (m.parse (wrap text flags)).map f.layout

def generated (m : Implementation α) (x : Original) : Source :=
  ⟨true,⟨m.render x,some x.flags⟩⟩

def frame (f : Family α) (m : Implementation α) (x : Original) (q : α) (h : World) : Frame :=
  ⟨h.nodes.length,m.render x,x.flags,f.layout q⟩

def evaluate (f : Family α) (m : Implementation α) (allow : Text → Bool) (x : Original)
    (h : World) :=
  if allow (m.program x) then create (parser f m) (generated m x) h else none

structure Evaluated (f : Family α) (m : Implementation α) (x : Original) (q : α) (h : World) : Prop where
  left : Input.Evaluated h (.add [47] (m.render x)) ([47] ++ m.render x)
  right : Input.Evaluated h (.add ([47] ++ m.render x) (47 :: x.flags)) (m.program x)
  policy : ∀ allow : Text → Bool, m.evaluate allow (m.program x) = some q ↔ allow (m.program x) = true
  success : ∀ allow : Text → Bool, evaluate f m allow x h =
    some (frame f m x q h,(h.allocate StringFlags.literal).2) ↔ allow (m.program x) = true
  literal : Created (parser f m) (generated m x) h (frame f m x q h)
    (h.allocate StringFlags.literal).2

theorem evaluated (orig : Origin f s h p t) (a : Admitted same m (original s) p q) :
    Evaluated f m (original s) q t := by
  let x := original s
  have made : create (parser f m) (generated m x) t =
      some (frame f m x q t,(t.allocate StringFlags.literal).2) := by
    have parse : parser f m (m.render x) x.flags = some (f.layout q) := by
      change (m.parse (m.program (original s))).map _ = _
      rw [a.parsed];rfl
    have test : (RegExpMatch.resolve t (RegExpTemplate.path (generated m x).direct) &&
        (Strings.allowed (generated m x).args.pattern && Strings.allowed (generated m x).args.code)) = true :=
      Bool.and_eq_true_iff.mpr ⟨orig.literal,Bool.and_eq_true_iff.mpr ⟨a.source,orig.flags⟩⟩
    rw [create]
    dsimp only
    rw [ite_eq_left test]
    change (parser f m (m.render x) x.flags).bind _ = _
    rw [parse];rfl
  refine ⟨Input.evaluated (t := .add [47] (m.render x))
    (RegExpPassage.allowed_left (a := [47] ++ m.render x) (b := 47::x.flags) a.program) t,
    Input.evaluated (t := .add ([47] ++ m.render x) (47::x.flags)) a.program t,
    a.policy,?_,created made⟩
  intro allow
  rw [evaluate,made]
  split
  next yes => exact ⟨fun _ => yes,fun _ => rfl⟩
  next no => exact ⟨fun eq => (by cases eq),fun yes => False.elim (no yes)⟩

theorem denied (f : Family α) (m : Implementation α) (blocked : allow (m.program x) = false)
    (h : World) : evaluate f m allow x h = none := by
  rw [evaluate,blocked];rfl

theorem distinct (orig : Origin f s h p t) (a : Admitted same m (original s) p q)
    (made : Created f.reader s h z t) :
    z.id ≠ (frame f m (original s) q t).id := by
  intro eq
  have missing := (evaluated orig a).literal.fresh
  rw [← eq,made.object] at missing
  cases missing

end JsProof.Test262.RegExpQuote
