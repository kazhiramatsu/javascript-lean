import FlowDeleteAliases

/-!
Expose an arguments delete as a request, including its change to the
parameter map. Return the resulting frame to the caller before saving
the status and evaluating the two independent observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.DeleteComposition.Arguments
open Objects DeleteArgs
open ArgumentScripts (Frame)
open GeneratorMeta (flag)

abbrev Code := Flow.Plan Frame Target Bool
abbrev Runtime := Flow.System Frame Target Bool

def heap : Flow.Component Store Empty Unit Frame Target Bool where
  view := Frame.heap
  put s h := {s with heap := h}
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := Empty.elim
  pack _ := true
  unpack _ := some ()
  roundtrip _ := rfl

theorem fits (sys : Runtime) : heap.Fits isolated sys :=
  ⟨fun q => (nomatch q), fun q => nomatch q⟩

def property (strict : Bool) (k : Key) : Code Bool :=
  .read fun f =>
    if DescriptorScripts.lookup f.heap "arguments" = some (.object f.id) then
      (heap.lift id (change strict f.id k f.links)).bind fun r =>
        .read fun g => .write {g with links := r.2} (.done r.1)
    else .blocked "unexpected arguments binding"

variable {sys : Runtime} {f g h : Frame} {strict b : Bool} {k : Key}
  {target : Target} {p : DeleteArgs.Program}

theorem property_iff :
    Flow.Runs sys (property strict k) f b g ↔ Member strict f k b g := by
  rw [property,Flow.Runs.read_iff,member_iff]
  split
  · rename_i seen
    rw [Flow.Runs.bind_iff]
    constructor
    · rintro ⟨⟨result,rest⟩,after,update,finish⟩
      obtain ⟨pair,t,ran,rfl,rfl⟩ := ((fits sys).iff id).mp update
      rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff] at finish
      obtain ⟨rfl,rfl⟩ := finish
      exact ⟨seen,rfl,ran⟩
    · rintro ⟨_,same,run⟩
      refine ⟨(b,g.links),_,(fits sys).forward id run rfl,.read (.write ?_)⟩
      cases g with
      | mk t i ls =>
        cases same
        exact .done
  · rename_i bad
    exact ⟨fun x => (by cases x),fun x => False.elim (bad x.1)⟩

def expand (strict : Bool) : Target → Code Bool
  | .binding x => .read fun f =>
      if strict then .blocked "unqualified delete"
      else match DescriptorScripts.lookup f.heap x with
        | some _ => .done false
        | none => .blocked "missing binding"
  | .slot i => property strict (Assign.indexKey i)
  | .callee => property strict ArgumentScripts.calleeKey

theorem expand_iff :
    Flow.Runs sys (expand strict target) f b g ↔ Deleted strict f target b g := by
  cases target with
  | slot | callee => exact property_iff
  | binding x =>
    rw [expand,Flow.Runs.read_iff,Deleted]
    constructor
    · intro run
      cases strict with
      | true => cases run
      | false =>
        cases seen : DescriptorScripts.lookup f.heap x with
        | none => rw [seen] at run; cases run
        | some v =>
          rw [seen] at run
          cases run
          exact ⟨rfl,⟨_,rfl⟩,rfl,rfl⟩
    · rintro ⟨rfl,⟨v,seen⟩,rfl,rfl⟩
      rw [seen]; exact .done

def check (p : DeleteArgs.Program) (b : Bool) : Code Unit :=
  .read fun s =>
    if observed s p.stored b = some (flag p.status) then
      match DeleteArgs.read s p.target with
      | none => .blocked "missing value"
      | some v =>
        if DeleteArgs.compare p.cmp v p.expected then .done () else .blocked "unexpected value"
    else .blocked "unexpected delete result"

theorem check_iff :
    Flow.Runs sys (check p b) g () h ↔
      g = h ∧ observed h p.stored b = some (flag p.status) ∧
        ∃ v, DeleteArgs.read h p.target = some v ∧ DeleteArgs.compare p.cmp v p.expected = true := by
  rw [check,Flow.Runs.read_iff]
  constructor
  · intro run
    split at run
    · rename_i seen
      split at run
      · cases run
      · rename_i v value
        split at run
        · rename_i eq
          cases run
          exact ⟨rfl,seen,_,value,eq⟩
        · cases run
    · cases run
  · rintro ⟨rfl,seen,v,value,eq⟩
    rw [ite_eq_left seen,value]
    dsimp only
    rw [ite_eq_left eq]
    exact .done

def program (p : DeleteArgs.Program) : Code Unit :=
  (.send p.target : Code Bool).bind fun result =>
    .read fun after => .write (keep after p.stored result) (check p result)

def Accepted (strict : Bool) (p : DeleteArgs.Program) (h : Frame) : Prop :=
  ∃ f, ArgumentScripts.Entered strict p.call f ∧
    Flow.VM.Trace (expand strict) (Flow.VM.start (program p) f) (Flow.VM.start (.done ()) h)

theorem accepted_iff : Accepted strict p h ↔ Passed strict p h := by
  constructor
  · rintro ⟨start,entered,trace⟩
    rw [Flow.VM.execution_iff,program,Flow.Runs.bind_iff] at trace
    obtain ⟨result,after,deleted,finish⟩ := trace
    rw [Flow.Runs.read_iff,Flow.Runs.write_iff,check_iff] at finish
    obtain ⟨same,seen,v,value,eq⟩ := finish
    exact ⟨_,_,_,_,entered,expand_iff.mp (Flow.Runs.send_iff.mp deleted).2,
      same.symm,seen,value,eq⟩
  · rintro ⟨start,result,after,v,entered,deleted,rfl,seen,value,eq⟩
    refine ⟨_,entered,Flow.VM.execution_iff.mpr (Flow.Runs.bind (a := result) (u := after) ?_ ?_)⟩
    · exact Flow.Runs.send_iff.mpr ⟨trivial,expand_iff.mpr deleted⟩
    · exact .read (.write (check_iff.mpr ⟨rfl,seen,_,value,eq⟩))

theorem severed {i : Nat} (ok : Accepted strict p h)
    (slot : p.target = .slot i) (positive : p.status = true) :
    (∃ o, h.heap.node h.id = some o ∧ o.own (Assign.indexKey i) = none) ∧
    ∀ l, l ∈ h.links → l.key ≠ Assign.indexKey i :=
  (accepted_iff.mp ok).severed slot positive

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts program h, LexedWith lexAll strict src ts ∧ parse ts = some program ∧
    Accepted strict program h

theorem pass_iff {strict src} : Pass strict src ↔ DeleteArgs.Pass strict src := by
  constructor
  · rintro ⟨_,_,_,lex,parsed,ok⟩; exact ⟨_,_,_,lex,parsed,accepted_iff.mp ok⟩
  · rintro ⟨_,_,_,lex,parsed,ok⟩; exact ⟨_,_,_,lex,parsed,accepted_iff.mpr ok⟩

end JsProof.Test262.DeleteComposition.Arguments
