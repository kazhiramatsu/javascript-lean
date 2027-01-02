import JSourceForFlowSyntax

/-! The machine really enters each new iteration, even inside a pending call. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open JsProof.Flow.VM
variable {A B : Type}

def ParsedFor.request (jump : Bool) : Request :=
  .iterate (.lit (Flow.flag true)) (ParsedFor.body jump) (some (.lit .undef))

def ParsedFor.frames {A : Type} (stack : VM.Stack Flow.World Request Reply A Reply) :
    Nat → VM.Stack Flow.World Request Reply A Reply
  | 0 => stack
  | k+1 => .push .done (ParsedFor.frames stack k)

def ParsedFor.head (jump : Bool) (s : Flow.World) (stack : VM.Stack Flow.World Request Reply A Reply) :
    VM.Config Flow.World Request Reply A := .active (.send (ParsedFor.request jump)) s stack

theorem ParsedFor.cycle (m : Flow.Module) (jump : Bool) (s : Flow.World)
    (stack : VM.Stack Flow.World Request Reply A Reply) :
    ∃ next, VM.step (expand m) (ParsedFor.head jump s stack) = .more next ∧
      VM.Trace (expand m) next (ParsedFor.head jump s (.push .done stack)) := by
  refine ⟨_,rfl,?_⟩
  cases jump <;> exact .next rfl (.next rfl (.next rfl (.next rfl .refl)))

theorem ParsedFor.prefix_steps (m : Flow.Module) (jump : Bool) (s : Flow.World)
    (stack : VM.Stack Flow.World Request Reply A Reply) (count : Nat) :
    VM.Trace (expand m) (ParsedFor.head jump s stack)
      (ParsedFor.head jump s (ParsedFor.frames stack count)) := by
  induction count with
  | zero => exact .refl
  | succ k ih =>
    obtain ⟨_,first,more⟩ := ParsedFor.cycle m jump s (ParsedFor.frames stack k)
    exact ih.trans (.next first more)

theorem ParsedFor.recurs (m : Flow.Module) (jump : Bool) (s : Flow.World)
    (k : VM.Stack Flow.World Request Reply A Reply) :
    Spins (expand m) (.active (.send (ParsedFor.request jump)) s k) := by
  apply recurring (fun u => ∃ tail : VM.Stack Flow.World Request Reply A Reply,
    u = .active (.send (ParsedFor.request jump)) s tail) ⟨k,rfl⟩
  rintro _ ⟨tail,rfl⟩
  obtain ⟨next,first,more⟩ := ParsedFor.cycle m jump s tail
  exact ⟨next,_,first,more,.push .done tail,rfl⟩

theorem ParsedFor.reaches (jump : Bool) :
    let m := ParsedFor.program jump
    ∃ s stack, VM.Trace (expand m) (VM.start (call m "spin" []) (Module.initial m))
      (ParsedFor.head jump s stack) := by
  intro m
  cases jump <;>
    exact ⟨_,_,.next rfl (.next rfl (.next rfl
      (.next rfl (.next rfl (.next rfl (.next rfl (.next rfl .refl)))))))⟩

theorem ParsedFor.enter (jump : Bool) :
    let m := ParsedFor.program jump
    Spins (expand m) (VM.start (call m "spin" []) (Module.initial m)) := by
  intro m
  obtain ⟨s,stack,path⟩ := ParsedFor.reaches jump
  exact (ParsedFor.recurs m jump s stack).before path

theorem ParsedFor.exhausted (jump : Bool) (fuel : Nat) :
    execute (ParsedFor.program jump) fuel "spin" [] = .exhausted :=
  (ParsedFor.enter jump).exhausted fuel

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ParsedFor.cycle
#print axioms JsProof.JSCert.Source.ParsedFor.prefix_steps
#print axioms JsProof.JSCert.Source.ParsedFor.recurs
#print axioms JsProof.JSCert.Source.ParsedFor.reaches
#print axioms JsProof.JSCert.Source.ParsedFor.enter
#print axioms JsProof.JSCert.Source.ParsedFor.exhausted
