import Test262DatePatternStore

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.DatePattern
open Objects Objects.Dates DateDisplayRealm
open Values (Text)
open Display (Style)
open RegExpCursor (Context)

structure Row where
  source : Source
  method : Style
  expected : Expect
  deriving Lean.ToExpr

structure Program where
  pattern : RegExpSyntax.Literal
  rows : List Row
  deriving Lean.ToExpr

def independent : Style → Bool
  | .calendar | .universal => true
  | .clock | .full => false

theorem same {m} (ok : independent m = true) (zone : Option Text) (a : Source) :
    rendered m zone a = rendered m none a := by
  unfold rendered
  cases h : Argument.primitive a.input with
  | none => rfl
  | some c =>
    cases c with
    | normal e => cases m with
      | calendar | universal => cases e <;> rfl
      | clock | full => cases ok
    | _ => rfl

def checkRows (rx : Context) (h : StringScripts.World) : List Row → Bool
  | [] => true
  | a::rows => independent a.method &&
      (rendered a.method none a.source).any fun s =>
      (observe rx h s a.expected).any fun t => checkRows rx t rows

def start (p : Program) := RegExpCursor.create p.pattern RegExpCursor.initial
def check (p : Program) := checkRows (start p).1 (start p).2 p.rows

inductive Runs (rx : Context) : Dates.World Unit → StringScripts.World → List Row →
    Dates.World Unit → StringScripts.World → Prop where
  | done : Runs rx w h [] w h
  | step : (∀ zone, rendered a.method zone a.source = some s) →
      Shown a.method none a.source w s i e t →
      Observed rx h s a.expected u → Runs rx t u rest v j → Runs rx w h (a::rest) v j

theorem run {w rx h rows} (pre : Ready w) (ok : checkRows rx h rows = true) :
    ∃ v j, Runs rx w h rows v j := by
  induction rows generalizing w h with
  | nil => exact ⟨_,_,.done⟩
  | cons a rest ih =>
    rw [checkRows,Bool.and_eq_true] at ok
    obtain ⟨indep,ok⟩ := ok
    cases source : rendered a.method none a.source with
    | none => rw [source] at ok; cases ok
    | some s =>
      rw [source] at ok
      change (observe rx h s a.expected).any (fun t => checkRows rx t rest) = true at ok
      cases hit : observe rx h s a.expected with
      | none => rw [hit] at ok; cases ok
      | some u =>
        rw [hit] at ok
        obtain ⟨_,_,_,seen,next⟩ := shown pre source
        obtain ⟨_,_,more⟩ := ih (h := u) next ok
        exact ⟨_,_,.step (fun tz => (same indep tz _).trans source) seen (observed hit) more⟩

def Verified (p : Program) :=
  let rx := (start p).1
  let h := (start p).2
  RegExpCursor.initial.node rx.id = none ∧ h.node rx.id = some StringFlags.literal ∧
  rx.code = p.pattern.code ∧ ∃ v j, Runs rx initial h p.rows v j

theorem verified {p} (ok : check p = true) : Verified p := by
  have alloc := RegExpCursor.allocated p.pattern RegExpCursor.initial
  exact ⟨alloc.1,alloc.2.1,alloc.2.2,run ready ok⟩

end JsProof.Test262.DatePattern
