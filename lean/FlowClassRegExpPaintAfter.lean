import FlowClassRegExpScanResults
import FlowClassRegExpPaint

/-! Do not extract captures until scanning has finished. With no matches the original string is returned without a callback. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ReplacementSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open RegExpReplace (Capture Captures Material)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {lib : RegExpMatches.Ops S}
open RegExpExec (Request)
open OrdinaryAccess (Dispatcher Dispatches)
variable {set : Dispatcher S Q R}
open RegExpReplace (Mode Boxer Results)

def output (m : Methods S Q R) (lib : RegExpMatches.Ops S) (box : Boxer S)
    (bound : Nat) (mode : Mode) (s : Text) : Results → Code S Q R Objects.Value
  | [] => .done (.normal (.primitive (.text s)))
  | i :: rest => next (render m lib.exec box bound mode s (i :: rest) {}) fun text =>
    .done (.normal (.primitive (.text text)))

theorem output_iff (ok : Models sys m lib.exec) (box bound mode s xs) :
    Implements sys (output m lib box bound mode s xs) (RegExpReplace.finish
      (RegExpReplace.render lib.exec box bound) mode s xs) := by
  cases xs with
  | nil => exact Implements.done _
  | cons i rest =>
    intro h out t
    rw [output,RegExpReplace.finish]
    refine proceed (render_iff ok box bound mode s (i :: rest) {}) ?_
    exact fun _ => Implements.done _

def gather (m : Methods S Q R) (set : Dispatcher S Q R) (lib : RegExpMatches.Ops S)
    (box : Boxer S) (bound i : Nat) (s : Text) (mode : Mode) (flags : Text) :=
  next (scan m set lib.exec (RegExpMatches.request i s flags) (lib.budget s))
    (output m lib box bound mode s)

theorem gather_iff (ok : Models sys m lib.exec) (store : Dispatches sys set lib.exec.setter)
    (box bound i s mode flags) :
    Implements sys (gather m set lib box bound i s mode flags)
      (RegExpReplace.gather lib (RegExpReplace.render lib.exec box bound) i s mode flags) :=
  proceed (scan_iff ok store (RegExpMatches.request i s flags) (lib.budget s))
    (output_iff ok box bound mode s)

theorem scan_then_paint (ok : Models sys m lib.exec) (store : Dispatches sys set lib.exec.setter)
    {box bound i s mode flags h v t}
    (ran : Runs sys (gather m set lib box bound i s mode flags) h (.normal v) t) :
    ∃ hits u, Runs sys (scan m set lib.exec (RegExpMatches.request i s flags) (lib.budget s))
      h (.normal hits) u ∧ Runs sys (output m lib box bound mode s hits) u (.normal v) t ∧
      RegExpReplace.Scanned lib.exec (RegExpMatches.request i s flags) (lib.budget s) h
        (.normal hits,u) := by
  obtain ⟨r,u,seen,rest⟩ := Runs.bind_iff.mp ran
  cases r with
  | normal xs => exact ⟨xs,u,seen,rest,(scanned ok store).mp seen⟩
  | _ => cases rest

end JsProof.Flow.ReplacementSchedule
