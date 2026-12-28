import Test262AnnexEvalEnvironment

/-!
Only the selected declaration allocates a fresh ordinary function in its block and copies the lexical binding to the variable environment. The function bodies here are empty or return a literal without side effects. The function object table and the accompanying return code table share the same allocated identifier.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEval
open GeneratorMeta (key unpack repack)
open Objects (ObjectId)

def allocate (s : State) (result : Literal) : ObjectId × State :=
  let (i,t) := s.functions.ordinary "f"
  (i,{s with functions := t,returns := (i,result)::s.returns})

def lookup (i : ObjectId) : List (ObjectId × Literal) → Option Literal
  | [] => none
  | (j,b)::bs => if i = j then some b else lookup i bs

def invoke (s : State) : V → Option V
  | .object i => do
    let .ordinary := s.functions.role i | none
    pure (← lookup i s.returns).value
  | _ => none

theorem newly_callable (s : State) (b) :
    let (i,t) := allocate s b
    invoke t (.object i) = some b.value := by
  dsimp only [allocate,GeneratorMeta.World.ordinary,GeneratorMeta.World.fresh,invoke,
    GeneratorMeta.World.role,GeneratorMeta.World.mark]
  rw [GeneratorMeta.slot,ite_eq_left rfl]
  dsimp only
  rw [lookup,ite_eq_left rfl]
  rfl

theorem write_frames {home x v s t} (ok : write home x v s = some t) :
    t.functions = s.functions ∧ t.returns = s.returns ∧ t.checked = s.checked := by
  cases home with
  | caller =>
    obtain ⟨⟨⟩,_,eq⟩ := unpack ok
    cases eq
    exact ⟨rfl,rfl,rfl⟩
  | global =>
    obtain ⟨_,_,eq⟩ := unpack ok
    cases eq
    exact ⟨rfl,rfl,rfl⟩

theorem read_write {home x v s t} (ok : write home x v s = some t) :
    get t home x = some v := by
  cases home with
  | global => exact (global_written ok).1
  | caller => exact (local_written ok).1

def publish (home : Home) (b : Literal) (s : State) : Option State :=
  let (i,t) := allocate s b
  write home .f (.object i) t

structure Installed (home : Home) (b : Literal) (s t : State) : Prop where
  frame : write home .f (.object (allocate s b).1) (allocate s b).2 = some t
  target : get t home .f = some (.object (allocate s b).1)
  call : invoke t (.object (allocate s b).1) = some b.value
  isolated : home = .caller → t.globals = s.globals
  unchanged : t.checked = s.checked

theorem publish_iff {home b s t} : publish home b s = some t ↔ Installed home b s t := by
  constructor
  · intro ok
    change write home .f (.object (allocate s b).1) (allocate s b).2 = some t at ok
    obtain ⟨fn,table,calls⟩ := write_frames ok
    refine ⟨ok,read_write ok,?_,?_,calls⟩
    · rw [invoke,fn,table]
      exact newly_callable .. 
    · rintro rfl
      exact (local_written ok).2
  · exact fun ok => ok.frame

structure BlockFrame where
  localF : V
  state : State

def enter (s : State) (b : Literal) : BlockFrame :=
  let (i,t) := allocate s b
  ⟨.object i,t⟩

def executeBlock (home : Home) (b : Block) (s : State) : Option State := do
  let some .f := b.form.selected | none
  let e := enter s b.result
  write home .f e.localF e.state

theorem executeBlock_iff {home b s t} :
    executeBlock home b s = some t ↔
      b.form.selected = some .f ∧ Installed home b.result s t := by
  rw [executeBlock,selects,← publish_iff]
  exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

theorem copied {home b s t} (ok : executeBlock home b s = some t) :
    get t home .f = some (enter s b.result).localF ∧
    invoke t (enter s b.result).localF = some b.result.value :=
  let p := (executeBlock_iff.mp ok).2
  ⟨p.target,p.call⟩

end JsProof.Test262.AnnexEval
