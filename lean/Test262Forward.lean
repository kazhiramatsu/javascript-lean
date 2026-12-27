import Test262ForwardExec

/-! Successful forwarding keeps the same arguments object across all
descriptor transitions, the method invocation and any escape. Every
observed call is checked in the actual Script mode. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ForwardScripts
open Objects Values

def Forwarded (strict : Bool) (functions : FrameScripts.Table) (h : Realm)
    (w : Wrapper) (v : V) (t : Realm) : Prop :=
  ∃ m start, Prepared strict (install h w) w.activation m ∧
    resume (install h w) m w.capture = some start ∧
    Returned strict functions m start w.result v t

def Finished (strict : Bool) (file : Script) (final : Realm) : Prop :=
  ∃ functions h t v u z, file.hoist = some (functions,h) ∧
    FrameScripts.Sequence strict functions h file.before t ∧
    Forwarded strict functions t file.wrapper v u ∧ file.caller.consume v u = some z ∧
    FrameScripts.Sequence strict functions z file.after final

def Completes (strict : Bool) (file : Script) : Prop :=
  observed file = true ∧ ∃ final, Finished strict file final

variable {strict : Bool} {h t : Realm} {functions : FrameScripts.Table}
  {v : V} {w : Wrapper} {file : Script}

theorem forward_iff :
    w.run strict functions h = some (v,t) ↔ Forwarded strict functions h w v t := by
  constructor
  · intro ok
    obtain ⟨m,setup,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨u,ready,ran⟩ := Assign.bind_some_iff.mp rest
    exact ⟨_,_,prepare_iff.mp setup,ready,returned_iff.mp ran⟩
  · rintro ⟨m,start,setup,ready,ran⟩
    exact Assign.bind_some_iff.mpr ⟨_,prepare_iff.mpr setup,
      Assign.bind_some_iff.mpr ⟨_,ready,returned_iff.mpr ran⟩⟩

theorem Forwarded.transfer (ok : Forwarded strict functions h w v t) :
    ∃ first, ∃ (m : ArgumentScripts.Frame) (start : Realm), ∃ method result after,
      Started strict (install h w) w.activation first ∧
      ArgumentScripts.Steps strict false first w.activation.body m ∧
      m.id = first.id ∧ (install h w).node m.id = none ∧
      start.node m.id = m.heap.node m.id ∧
      Invoked strict functions m start method (.normal result,after) := by
  obtain ⟨m,start,prepared,ready,done⟩ := ok
  obtain ⟨_,_,_,_,fresh,_⟩ := prepared.origin
  obtain ⟨first,began,steps⟩ := prepared
  obtain ⟨method,result,after,ran⟩ := done.first
  exact ⟨_,_,_,_,_,_,began,steps,steps.identity,fresh,resume_node ready _,ran⟩

theorem Forwarded.strict_unmapped (ok : Forwarded true functions h w v t) :
    ∃ (m : ArgumentScripts.Frame) (start : Realm), m.links = [] ∧ Returned true functions m start w.result v t := by
  obtain ⟨_,_,prepared,_,done⟩ := ok
  exact ⟨_,_,prepared.unmapped,done⟩

theorem finish_iff : file.run strict = some t ↔ Finished strict file t := by
  constructor
  · intro ok
    obtain ⟨⟨f,h⟩,hoisted,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨before,began,rest⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨⟨value,after⟩,ran,more⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨u,received,done⟩ := Assign.bind_some_iff.mp more
    exact ⟨_,_,_,_,_,_,hoisted,(FrameScripts.execute_iff _ _ _ _ _).mp began,
      forward_iff.mp ran,received,(FrameScripts.execute_iff _ _ _ _ _).mp done⟩
  · rintro ⟨_,_,_,_,_,_,hoisted,began,ran,received,done⟩
    exact Assign.bind_some_iff.mpr ⟨_,hoisted,
      Assign.bind_some_iff.mpr ⟨_,(FrameScripts.execute_iff _ _ _ _ _).mpr began,
      Assign.bind_some_iff.mpr ⟨_,forward_iff.mpr ran,
      Assign.bind_some_iff.mpr ⟨_,received,(FrameScripts.execute_iff _ _ _ _ _).mpr done⟩⟩⟩⟩

theorem Finished.unique {other : Realm} (one : Finished strict file t)
    (two : Finished strict file other) : t = other :=
  Option.some.inj ((finish_iff.mpr one).symm.trans (finish_iff.mpr two))

theorem inMode_iff : inMode strict file = true ↔ Completes strict file := by
  rw [inMode,Bool.and_eq_true]
  constructor
  · rintro ⟨used,ok⟩
    cases result : file.run strict with
    | none => rw [result] at ok; cases ok
    | some t => exact ⟨used,t,finish_iff.mp result⟩
  · rintro ⟨used,t,done⟩
    rw [finish_iff.mpr done]
    exact ⟨used,rfl⟩

theorem check_iff : check file = true ↔ ∀ strict, Completes strict file := by
  rw [check,Bool.and_eq_true,inMode_iff,inMode_iff]
  exact ⟨fun pair mode => by cases mode; exact pair.1; exact pair.2,
    fun all => ⟨all false,all true⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts file, LexedWith (FrameScan.lexCut a b) strict effective ts ∧
    parse ts = some file ∧ Completes strict file

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : FrameScan.lexCut a b body = .ok ts) (parsed : parse ts = some file)
    (ok : check file = true) (strictMode : Bool) :
    Pass strictMode (script strictMode src) :=
  ⟨a,b,ts,file,lexedWith _ bind comment tokens strictMode,parsed,check_iff.mp ok strictMode⟩

end JsProof.Test262.ForwardScripts
