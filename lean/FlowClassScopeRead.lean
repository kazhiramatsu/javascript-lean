import FlowClassScopeInvoke

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ScopeFlow
open Values Objects PrivateScope
open Flow (Runs)
open ClassFlow (ProgramStep)
open Flow.Effect (Implements)

variable {s : State} {h t : Store} {d : Datum} {r i : ObjectId}

def value (x : ProgramStep Reply) : ProgramStep Datum :=
  x.bind fun
    | .value v => .done v
    | .error _ => .blocked "expected a normal private result"

theorem value_iff {fs : Functions} {x : ProgramStep Reply} :
    Runs (slots fs) (value x) h d t ↔ Runs (slots fs) x h (.value d) t := by
  rw [value,Runs.bind_iff]
  constructor
  · rintro ⟨v,u,obs,last⟩
    cases v with
    | error => cases last
    | value =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp last
      exact obs
  · exact fun ok => ⟨_,_,ok,.done⟩

def readGate (s : State) (r i : ObjectId) : ProgramStep Datum :=
  ClassFlow.choose (lookup i s.gates) fun fn => value (closure fn r [])

theorem read_gate :
    Runs (slots s.functions) (readGate s r i) h d t ↔
      getter s i (.object r) [] h = (.normal (.primitive d),t) := by
  rw [readGate,ClassFlow.choose_iff]
  constructor
  · rintro ⟨fn,found,ran⟩
    rw [value_iff,ran_iff] at ran
    rw [getter.eq_def,found]
    dsimp only
    rw [ran]
    rfl
  · intro ok
    obtain ⟨fn,found,applied⟩ := getter_applied ok
    exact ⟨fn,found,value_iff.mpr (closure_iff.mpr applied)⟩

def fromDescriptor (s : State) (r : ObjectId) : Option Descriptor → ProgramStep Datum
  | none | some (.accessor none ..) => .done .undef
  | some (.accessor (some i) ..) => readGate s r i
  | some (.data (.primitive d) ..) => .done d
  | some (.data _ ..) => .blocked "expected primitive in property"

theorem from_descriptor {desc : Option Descriptor} :
    Runs (slots s.functions) (fromDescriptor s r desc) h d t ↔
      readDescriptor (getter s) h (.object r) desc = (.normal (.primitive d),t) := by
  cases desc with
  | none =>
    rw [fromDescriptor,Runs.done_iff,readDescriptor,Prod.mk.injEq,
      Objects.Completion.normal.injEq,Objects.Value.undef,Objects.Value.primitive.injEq]
  | some desc =>
    cases desc with
    | accessor g =>
      cases g with
      | none =>
        rw [fromDescriptor,Runs.done_iff,readDescriptor,Prod.mk.injEq,
          Objects.Completion.normal.injEq,Objects.Value.undef,Objects.Value.primitive.injEq]
      | some i => exact read_gate
    | data v =>
      cases v with
      | primitive =>
        rw [fromDescriptor,Runs.done_iff,readDescriptor,Prod.mk.injEq,
          Objects.Completion.normal.injEq,Objects.Value.primitive.injEq]
      | _ => constructor <;> intro bad <;> cases bad

def read (s : State) (r : ObjectId) (k : Key) : ProgramStep Datum :=
  ClassFlow.fetch (fun h => search h r k h.nodes.length) fun hit =>
    fromDescriptor s r (hit.map Found.descriptor)

theorem read_iff {k : Key} :
    Runs (slots s.functions) (read s r k) h d t ↔
      Get (getter s) h r k (.object r) h.nodes.length (.normal (.primitive d),t) := by
  rw [read,ClassFlow.fetch,Runs.read_iff,get_iff,Objects.get]
  cases search h r k h.nodes.length with
  | none => constructor <;> intro bad <;> cases bad
  | some => rw [ClassFlow.choose,from_descriptor,Option.map_some,Option.some.injEq]

def observe (s : State) : PrivateScope.Expr → ProgramStep Datum
  | .call c => value (invoke s c)
  | .read path name =>
    ClassFlow.fetch path.eval fun base => ClassFlow.choose (nameKey name) (read s base)

theorem observe_iff {e : PrivateScope.Expr} :
    Runs (slots s.functions) (observe s e) s.heap d t ↔ Observed s e d t := by
  cases e with
  | call c =>
    rw [observe,value_iff,invoke_iff]
    exact ⟨.call,fun done => by cases done; assumption⟩
  | read path name =>
    rw [observe,ClassFlow.fetch,Runs.read_iff,ClassFlow.choose_iff]
    constructor
    · rintro ⟨base,source,rest⟩
      obtain ⟨k,eq,ran⟩ := ClassFlow.choose_iff.mp rest
      exact .read source eq (read_iff.mp ran)
    · intro ok
      cases ok with
      | read source eq ran =>
        exact ⟨_,source,ClassFlow.choose_iff.mpr ⟨_,eq,read_iff.mpr ran⟩⟩

end JsProof.Test262.Classes.ScopeFlow
