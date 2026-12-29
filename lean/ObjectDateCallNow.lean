import ObjectDate

/-! ECMA-262 §21.4.2.1, the branch without NewTarget.
Only evaluated arguments appear here. Current UTC milliseconds
and the returned ToDateString text are parameters. Clients may
prove facts independent of both, without choosing a time zone. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Dates.CallNow
open Values (Text)
variable {S : Type}

structure Reading where
  milliseconds : Int
  valid : (Epoch.finite milliseconds).Valid

abbrev Format := Reading → Text

def run (display : Format) (now : Reading) (w : World S) (_args : List Value) :
    Objects.Completion Value × World S :=
  (.normal (.primitive (.text (display now))),w)

inductive Steps (display : Format) (now : Reading) (w : World S) (args : List Value) :
    Objects.Completion Value × World S → Prop where
  | current : (Epoch.finite now.milliseconds).Valid → s = display now →
      Steps display now w args (.normal (.primitive (.text s)),w)

theorem run_iff {display now w args} {out : Objects.Completion Value × World S} :
    run display now w args = out ↔ Steps display now w args out := by
  constructor
  · intro h; cases h; exact .current now.valid rfl
  · intro h; cases h with | current _ eq => cases eq; rfl

theorem ignores (display : Format) (now : Reading) (w : World S) (a b : List Value) :
    run display now w a = run display now w b := rfl

theorem executed (display : Format) (now : Reading) (w : World S) (args : List Value) :
    Steps display now w args (.normal (.primitive (.text (display now))),w) :=
  run_iff.mp rfl

end JsProof.Objects.Dates.CallNow
