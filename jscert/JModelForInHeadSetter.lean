import JModelForInHeadSource

/-!
The second traversal starts at the first traversal's final heap. Its
key is assigned to an array receiver with a setter installed on the
prototype. The setter receives that array and the emitted key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInHeadSetter
open Test262 Test262.ForInHead
open ForOf.Lexical (Atom Answer)
open GeneratorMeta (Store)
open IsolatedRead
open AsyncMachine (Ends)
attribute [local congr] ModuleLogic.next ModuleLogic.transition

abbrev Extra := ForInHead.State

def write (first v : Atom) (s : Extra) : Job (Objects.Heap Extra) :=
  (demand install).bind fun proto =>
    (demand (Objects.Arrays.literal (some 1) [some first])).bind fun arr =>
      (demand (Objects.set invoke (world arr proto s) 0 one v (.object 0) 2)).bind fun result =>
        demand (ForInHead.accepted result)

theorem write_eq (first v : Atom) (s : Extra) :
    extract (write first v s) = ForInHead.put first v s := by
  simp only [write,ForInHead.put,link,asked]
  rfl

theorem invoked {first v : Atom} {s : Extra} {h} (exec : Ends (write first v s) () h ()) :
    h.extra = sent s v ∧ h.node 0 = some (array first) ∧ h.node 1 = some installed ∧
    Objects.Arrays.lengthOf (array first) = some (1,true) ∧ (array first).own one = none := by
  rw [trace,write_eq] at exec
  exact after_set exec

def begin (h : Store) : Job (Atom × Store) :=
  (ForInNames.scan h 3).bind fun
    | ([k],t) => (demand (outer [ForInScope.text k])).bind fun
      | .normal v => .done (v,t)
      | _ => .blocked "missing outer binding"
    | _ => .blocked "expected one initial name"

def again (first : Atom) (h : Store) (s : Extra) : Job (Extra × Store) :=
  (ForInNames.scan h 3).bind fun
    | ([k],t) => (write first (ForInScope.text k) s).bind fun a => .done (a.extra,t)
    | _ => .blocked "expected one repeated name"

theorem begin_eq (h : Store) : extract (begin h) = firstPass h := by
  rw [begin,link,ForInNames.scanned,firstPass]
  refine ModuleLogic.transition rfl ?_
  rintro ⟨ks,t⟩
  cases ks with
  | nil => rfl
  | cons k ks => cases ks <;> rfl

theorem again_eq (first : Atom) (h : Store) (s : Extra) :
    extract (again first h s) = secondPass first h s := by
  rw [again,link,ForInNames.scanned,secondPass]
  refine ModuleLogic.transition rfl ?_
  rintro ⟨ks,t⟩
  cases ks with
  | nil => rfl
  | cons k ks =>
    cases ks with
    | cons => rfl
    | nil =>
      dsimp only
      rw [link,write_eq]
      rfl

def both (s : Extra) : Job (Atom × Extra × Store) :=
  ForInHeadSource.create.bind fun h =>
  (begin h).bind fun first =>
  (again first.1 first.2 s).bind fun pair =>
  .done (first.1,pair.1,pair.2)

theorem both_eq (s : Extra) : extract (both s) = dual s := by
  rw [both,link,ForInHeadSource.create,asked,dual]
  refine ModuleLogic.transition rfl ?_
  intro h
  rw [link,begin_eq]
  refine ModuleLogic.transition rfl ?_
  rintro ⟨x,t⟩
  dsimp only
  rw [link,again_eq]
  rfl

def answers : Job (List Answer) :=
  (both {}).bind fun r => .done [.normal r.1,.normal r.2.1.value]

theorem answers_eq : extract answers = results := by
  rw [answers,link,both_eq,results]
  rfl

end JsProof.JSCert.Registered.ForInHeadSetter
