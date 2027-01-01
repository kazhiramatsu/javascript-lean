import FlowClassPrivateBaseCaught
import FlowClassThread

/-! The query protocol requires two increments before coercion, followed
    by one in the catch path. Keep a separate symbol serial per query. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateBase.BaseFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.Effect (Implements)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {p : Program} {q : Query} {a : Address}

variable {b b' : Counter} {qs rest : List Query}

def command (p : Program) (b : Counter) (q : Query) : ProgramStep Counter :=
  (expect p.write q.value.isSome).bind fun _ =>
  (activate p).bind fun a =>
  (increment b.count).bind fun first =>
  (increment first).bind fun second =>
  (failAt a.owner b.serial q).bind fun _ =>
  finish q b.serial second

theorem command_iff :
    Flow.Runs machine (command p b q) h b' t ↔ Step p (state h b) q (state t b') := by
  rw [command,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,shape,more⟩
    obtain ⟨write,rfl⟩ := expect_iff.mp shape
    obtain ⟨_,_,active,more⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨_,_,one,more⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨first,rfl⟩ := increment_iff.mp one
    obtain ⟨_,_,two,more⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨second,rfl⟩ := increment_iff.mp two
    obtain ⟨⟨⟩,_,failed,done⟩ := Flow.Runs.bind_iff.mp more
    exact ⟨write,_,_,_,_,_,active_iff.mp active,first,second,failed_iff.mp failed,
      finish_iff.mp done⟩
  · rintro ⟨write,_,_,_,_,_,active,first,second,failed,done⟩
    exact ⟨(),_,expect_iff.mpr ⟨write,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨_,_,active_iff.mpr active,Flow.Runs.bind_iff.mpr
        ⟨_,_,increment_iff.mpr ⟨first,rfl⟩,Flow.Runs.bind_iff.mpr
          ⟨_,_,increment_iff.mpr ⟨second,rfl⟩,Flow.Runs.bind_iff.mpr
            ⟨(),_,failed_iff.mpr failed,finish_iff.mpr done⟩⟩⟩⟩⟩

def commands (p : Program) := Flow.Thread.compile (command p)

theorem commands_iff :
    Flow.Runs machine (commands p b qs) h b' t ↔ Runs p (state h b) qs (state t b') := by
  induction qs generalizing h b with
  | nil =>
    constructor
    · intro ran
      cases ran
      exact .done _
    · intro ran
      cases b
      cases b'
      cases ran
      exact .done ..
  | cons q qs ih =>
    rw [commands,Flow.Thread.cons]
    constructor
    · rintro ⟨_,_,first,last⟩
      exact .next (command_iff.mp first) (ih.mp last)
    · intro ran
      cases ran with
      | @next _ mid _ _ _ first last =>
        obtain ⟨heap,n,i⟩ := mid
        exact ⟨⟨n,i⟩,heap,command_iff.mpr first,ih.mpr last⟩

def Evaluates (p : Program) (b : Counter) (h : World) (qs : List Query)
    (b' : Counter) (t : World) :=
  Flow.VM.Trace expand (Flow.VM.start (commands p b qs) h) (Flow.VM.start (.done b') t)

theorem append_iff : Evaluates p b h (qs ++ rest) b' t ↔
    ∃ c u, Evaluates p b h qs c u ∧ Evaluates p c u rest b' t :=
  Flow.Thread.trace_append

theorem counted (ok : Evaluates p b h qs b' t) :
    b'.count = b.count + qs.length * 3 ∧ b'.serial = b.serial + qs.length :=
  (commands_iff.mp (Flow.VM.execution_iff.mp ok)).counted

end JsProof.Test262.ClassPrivateBase.BaseFlow
