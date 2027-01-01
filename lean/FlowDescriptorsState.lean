import FlowDescriptorsEffect
import FlowSeries

/-!
Declaration instantiation is one pass over the entire Script. Only the
execution pass is split when appending commands. A for-in loop freezes
its list of keys and changes the local bindings once for each visited key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 5000
namespace JsProof.Test262.Descriptors
open Values Objects DescriptorScripts
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next lift normal require inspect prepare)

variable {sys : Runtime} {h t u : Store} {strict helper : Bool}
  {x : V} {result : Objects.Completion V} {e : DescriptorScripts.Expr} {a : DescriptorScripts.Action}
variable {A : Type} {ys : List A} {update : Store → A → Store}
  {obj key out : String} {name : Text} {program : List Statement}

def commit (change : Store → Store) : Code Unit := .read fun h => .write (change h) (.done ())

theorem commit_iff {change : Store → Store} :
    Runs sys (commit change) h () t ↔ change h = t := by
  rw [commit,Runs.read_iff,Runs.write_iff,Runs.done_iff,and_iff_right rfl]

def process (update : Store → A → Store) : List A → Code Unit :=
  Flow.Series.compile fun item => commit fun h => update h item

theorem process_iff : Runs sys (process update ys) h () t ↔ ys.foldl update h = t := by
  induction ys generalizing h with
  | nil => exact Flow.Series.empty
  | cons y more ih =>
    rw [process,Flow.Series.cons,List.foldl_cons]
    constructor
    · rintro ⟨_,first,tail⟩
      cases commit_iff.mp first
      exact ih.mp tail
    · intro done
      exact ⟨_,commit_iff.mpr rfl,ih.mpr done⟩

def setup : List Statement → Code Unit := process declared

theorem setup_iff : Runs sys (setup program) fresh () t ↔ initial program = t :=
  process_iff

def assignName (name : String) (rhs : DescriptorScripts.Expr) : Code Unit :=
  supply (fun h => DescriptorScripts.lookup h name) fun _ =>
  normal (expr rhs) fun value => commit fun t => bindName t name value

theorem assignName_iff : Runs sys (assignName key e) h () t ↔ Bound h key e t := by
  rw [assignName,supply_iff,Bound]
  constructor
  · rintro ⟨_,found,rest⟩
    obtain ⟨_,_,init,assigned⟩ := Flow.ObjectEffect.normal_iff.mp rest
    exact ⟨_,_,_,found,expr_iff.mp init,(commit_iff.mp assigned).symm⟩
  · rintro ⟨_,_,_,found,init,rfl⟩
    exact ⟨_,found,Flow.ObjectEffect.normal_iff.mpr ⟨_,_,expr_iff.mpr init,commit_iff.mpr rfl⟩⟩

def forIn (key obj : String) (name : Text) (out : String) : Code Unit :=
  supply (fun h => DescriptorScripts.lookup h out) fun _ =>
  supply (fun h => DescriptorScripts.lookup h obj) fun value =>
  supply (fun h => receiver h value) fun i =>
  supply (fun h => keys h i [] h.nodes.length) fun names =>
  process (visit key out name) names

theorem forIn_iff : Runs sys (forIn key obj name out) h () t ↔
    enumerate h key obj name out = some t := by
  rw [forIn,enumerate]
  rw [supply_iff]
  constructor
  · rintro ⟨_,flag,more⟩
    obtain ⟨_,binding,more⟩ := supply_iff.mp more
    obtain ⟨_,target,more⟩ := supply_iff.mp more
    obtain ⟨_,list,done⟩ := supply_iff.mp more
    exact Assign.bind_some_iff.mpr ⟨_,flag,Assign.bind_some_iff.mpr ⟨_,binding,
      Assign.bind_some_iff.mpr ⟨_,target,Assign.bind_some_iff.mpr ⟨_,list,
        congrArg some (process_iff.mp done)⟩⟩⟩⟩
  · intro ok
    obtain ⟨_,flag,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,binding,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,target,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,list,done⟩ := Assign.bind_some_iff.mp more
    exact ⟨_,flag,supply_iff.mpr ⟨_,binding,supply_iff.mpr ⟨_,target,
      supply_iff.mpr ⟨_,list,process_iff.mpr (Option.some.inj done)⟩⟩⟩⟩

end JsProof.Test262.Descriptors
