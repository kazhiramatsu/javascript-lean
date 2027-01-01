import FlowLinear
import FlowComponent

/-!
Run a non-requesting prefix followed by a full VM program selected by
the prefix result. The two stores are disjoint. The suffix can perform
arbitrary requests and cannot overwrite the prefix evidence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.LinearPrefix

variable {L W Q R A B : Type}

def left : Component L Empty Empty (L × W) Q R where
  view := Prod.fst
  put s a := (a,s.2)
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := Empty.elim
  pack := Empty.elim
  unpack _ := none
  roundtrip r := nomatch r

def right : Component W Q R (L × W) Q R where
  view := Prod.snd
  put s b := (s.1,b)
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := id
  pack := id
  unpack := some
  roundtrip _ := rfl

def expansion (e : Expansion W Q R) : Expansion (L × W) Q R :=
  fun q => right.lift id (e q)

theorem first (e : Expansion W Q R) :
    left.Fits Linear.machine (plain (expansion (L := L) e)) :=
  ⟨fun q => (nomatch q),fun q => nomatch q⟩

theorem second (e : Expansion W Q R) :
    right.Fits (plain e) (plain (expansion (L := L) e)) :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

def compile (x : Linear.Code L A) (k : A → Plan W Q R B) : Plan (L × W) Q R (A × B) :=
  (left.lift id x).bind fun a => right.lift (Prod.mk a) (k a)

variable {e : Expansion W Q R} {x : Linear.Code L A} {k : A → Plan W Q R B}
  {l h : L} {s t : W} {a : A} {b : B}

theorem runs_iff :
    Runs (plain (expansion e)) (compile x k) (l,s) (a,b) (h,t) ↔
      Runs Linear.machine x l a h ∧ Runs (plain e) (k a) s b t := by
  rw [compile,Runs.bind_iff]
  constructor
  · rintro ⟨actual,⟨mid,ambient⟩,pre,post⟩
    obtain ⟨before,eq⟩ := (first e).runs_iff.mp pre
    change (mid,s) = (mid,ambient) at eq
    cases eq
    obtain ⟨out,u,after,same,endState⟩ := (second e).iff _ |>.mp post
    change (mid,u) = (h,t) at endState
    cases same
    cases endState
    exact ⟨before,after⟩
  · rintro ⟨pre,post⟩
    exact ⟨a,(h,s),(first e).runs_iff.mpr ⟨pre,rfl⟩,
      ((second e).iff _).mpr ⟨b,t,post,rfl,rfl⟩⟩

theorem trace_iff :
    VM.Trace (expansion e) (VM.start (compile x k) (l,s)) (VM.start (.done (a,b)) (h,t)) ↔
      VM.Trace Linear.expansion (VM.start x l) (VM.start (.done a) h) ∧
      VM.Trace e (VM.start (k a) s) (VM.start (.done b) t) := by
  rw [VM.execution_iff,VM.execution_iff,VM.execution_iff,runs_iff]

end JsProof.Flow.LinearPrefix
