import JSourceCallDiagnosticFrame

/-!
Outermost invocation first. Each link records the argument under
evaluation. The final frame is reported separately as the callee.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallDiagnostic
open CallTree (Tree Code)
open CallReader (Parsed)
open CallPosition
open CallOrder (atPath pathFor First)
open CallVisit (Probe Event Rule)
variable {source : String} {doc : Document} {q child : Code} {p : Pipe.Package}
  {path alt : List Nat} {args : List Code} {n i j : Nat}
  {x y : Flow.Val} {s : Flow.World} {a : Probe} {accepts : Rule} {cfg : Concrete.Input}

structure Parent where
  caller : Frame
  argument : Nat
  deriving Repr, DecidableEq

def parents (doc : Document) (path : List Nat) : List Nat → Option (List Parent)
  | [] => some []
  | i :: rest => do
    let f ← frame doc path
    let outer ← parents doc (path ++ [i]) rest
    some (⟨f,i⟩ :: outer)

inductive Encloses (source : String) (doc : Document) :
    List Nat → List Nat → List Parent → Prop where
  | root {path : List Nat} : Encloses source doc path [] []
  | step {path : List Nat} {i : Nat} {rest : List Nat} {p : Pipe.Package} {args : List Code}
      {f : Frame} {chain : List Parent} :
      Anchored source doc path p args f →
      Encloses source doc (path ++ [i]) rest chain →
      Encloses source doc path (i :: rest) (⟨f,i⟩ :: chain)

variable {chain : List Parent} {f g : Frame}

theorem Encloses.result (h : Encloses source doc path alt chain)
    (ready : Indexed source doc) : parents doc path alt = some chain := by
  induction h with
  | root => rfl
  | step outer _ ih => rw [parents,outer.result ready,ih]; rfl

theorem parents_total (ready : Indexed source doc)
    (found : atPath doc.tree (path ++ alt) = some q) :
    ∃ chain, parents doc path alt = some chain ∧ Encloses source doc path alt chain := by
  induction alt generalizing path with
  | nil => exact ⟨[],rfl,.root⟩
  | cons i rest ih =>
    obtain ⟨_,_,parent,_⟩ := earlier_call found
    obtain ⟨f,_,h⟩ := frame_total ready parent
    obtain ⟨chain,_,links⟩ := ih (path := path ++ [i]) (by rw [List.append_assoc]; exact found)
    have all := Encloses.step h links
    exact ⟨_,all.result ready,all⟩

theorem parents_iff (ready : Indexed source doc)
    (found : atPath doc.tree (path ++ alt) = some q) :
    parents doc path alt = some chain ↔ Encloses source doc path alt chain := by
  obtain ⟨_,run,h⟩ := parents_total ready found
  exact ⟨fun eq => Option.some.inj (run.symm.trans eq) ▸ h,fun k => k.result ready⟩

theorem Encloses.path_eq (h : Encloses source doc path alt chain) :
    chain.map Parent.argument = alt := by
  induction h with
  | root => rfl
  | step _ _ ih => exact congrArg (List.cons _) ih

def nextFrame (final : Frame) : List Parent → Frame
  | [] => final
  | e :: _ => e.caller

def Linked (final : Frame) : List Parent → Prop
  | [] => True
  | e :: rest =>
    e.caller.actuals[e.argument]? = some (nextFrame final rest).call ∧
    (nextFrame final rest).path = e.caller.path ++ [e.argument] ∧ Linked final rest

theorem Encloses.links (h : Encloses source doc path alt chain)
    (target : Anchored source doc (path ++ alt) p args f) :
    (∃ p args, Anchored source doc path p args (nextFrame f chain)) ∧ Linked f chain := by
  induction h with
  | root => rw [List.append_nil] at target; exact ⟨⟨_,_,target⟩,trivial⟩
  | @step path i rest pkg children g outer here _ ih =>
    obtain ⟨⟨_,_,next⟩,linked⟩ := ih (by rw [List.append_assoc]; exact target)
    exact ⟨⟨_,_,here⟩,here.argument next,by rw [here.path_eq,next.path_eq],linked⟩

theorem Encloses.member {e : Parent} (h : Encloses source doc path alt chain)
    (mem : e ∈ chain) : ∃ before after p args,
      alt = before ++ e.argument :: after ∧
      Anchored source doc (path ++ before) p args e.caller := by
  induction h with
  | root => cases mem
  | @step path i rest pkg children g outer here _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨[],rest,_,_,rfl,by rw [List.append_nil]; exact here⟩
    obtain ⟨before,after,_,_,eq,seen⟩ := ih later
    exact ⟨i :: before,after,_,_,congrArg (List.cons i) eq,by
      rw [List.append_assoc] at seen; exact seen⟩

end JsProof.JSCert.Source.CallDiagnostic

#print axioms JsProof.JSCert.Source.CallDiagnostic.Encloses.result
#print axioms JsProof.JSCert.Source.CallDiagnostic.parents_total
#print axioms JsProof.JSCert.Source.CallDiagnostic.parents_iff
#print axioms JsProof.JSCert.Source.CallDiagnostic.Encloses.path_eq
#print axioms JsProof.JSCert.Source.CallDiagnostic.Encloses.links
#print axioms JsProof.JSCert.Source.CallDiagnostic.Encloses.member
