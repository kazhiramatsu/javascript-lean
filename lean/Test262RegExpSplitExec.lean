import Test262RegExpSplitResult

/-! An exec call carries the actual splitter and subject. Execute
commands in order, preserving a write even if a later command or
the result expression throws. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitDynamic
open Objects
open StringScripts (World)
open RegExpClosures (Activation Action Reply action Acted acted)

structure Body where
  commands : List Action
  result : Exit
  deriving Lean.ToExpr

def execute (a : Activation) (e : Exit) : World → List Action → Option Reply
  | h,[] => finish h e
  | h,x :: xs => Outcome.after (action a h x) fun _ t => execute a e t xs

inductive Executed (a : Activation) (e : Exit) : World → List Action → Reply → Prop where
  | done : Finished h e out → Executed a e h [] out
  | next : Acted a h x (.normal v,t) → Executed a e t xs out →
      Executed a e h (x :: xs) out
  | thrown : Acted a h x (.throwValue v,t) → Executed a e h (x :: xs) (.throwValue v,t)
  | error : Acted a h x (.typeError,t) → Executed a e h (x :: xs) (.typeError,t)

theorem executed (hit : execute a e h xs = some out) : Executed a e h xs out := by
  induction xs generalizing h with
  | nil => exact .done (finished hit)
  | cons x xs ih =>
    rw [execute,Outcome.after] at hit
    obtain ⟨⟨c,t⟩,head,tail⟩ := Assign.bind_some_iff.mp hit
    cases c with
    | normal => exact .next (acted head) (ih tail)
    | typeError => cases tail;exact .error (acted head)
    | throwValue => cases tail;exact .thrown (acted head)

def callback (b : Body) : RegExpCallback.Action :=
  fun h receiver args => execute ⟨receiver,args⟩ b.result h b.commands

theorem called {b : Body}
    (hit : callback b h (.object i) [.primitive (.text text)] = some out) :
    Executed ⟨.object i,[.primitive (.text text)]⟩ b.result h b.commands out :=
  executed hit

theorem stops (h : World) (i : ObjectId) (text : Values.Text) :
    callback ⟨[],.raise⟩ h (.object i) [.primitive (.text text)] =
      some (StringScripts.raiseError h) := rfl

end JsProof.Test262.RegExpSplitDynamic
