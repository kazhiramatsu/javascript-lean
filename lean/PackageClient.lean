import PackageLaws

/-!
Execute an arbitrary finite sequence of public calls, selected by the
exported names a client sees. A client observes each completion, including
a specified exception, before issuing the next request. Only a completion
and a history are produced. The pure fragment has no state to thread.
-/
set_option backward.match.sparseCases false

namespace JsProof.Package

def dispatch (i : Image) (path name : String) : Option String :=
  (i.api.find? (fun a => a.subpath == path && a.name == name)).map API.target

def Exact (i : Image) : Prop :=
  i.api.all (fun a => decide (dispatch i a.subpath a.name = some a.target)) = true

structure Request where
  subpath : String
  name : String
  args : Args

def implementation (i : Image) (r : Request) :=
  (dispatch i r.subpath r.name).bind (lookup i.graph.program)

def Ready (i : Image) (r : Request) :=
  ∃ f, implementation i r = some f ∧ Typed f r.args

def Answers (i : Image) (r : Request) (out : Completion) (tr : History) :=
  ∃ f, implementation i r = some f ∧ Admits f r.args ∧
    CallsRespect i.graph.program (start f r.args) ∧ expected f r.args = some out ∧
    Exec i.graph.program (start f r.args) out tr

inductive Session (i : Image) : List Request → List (Completion × History) → Prop where
  | done : Session i [] []
  | call : Answers i r out tr → Session i rs answers → Session i (r::rs) ((out,tr)::answers)

variable {raw : String} {i : Image} {r : Request}

theorem publicName (exactNames : Exact i) (a) (h : a ∈ i.api) :
    dispatch i a.subpath a.name = some a.target :=
  of_decide_eq_true (Rows.every exactNames a h)

theorem ready (bound : Bound raw i) (ok : Verified raw) (input : Ready i r) :
    ∃ out tr, Answers i r out tr := by
  obtain ⟨f,found,typed⟩ := input
  have resolved := found
  unfold implementation dispatch at found
  cases hit : i.api.find? (fun a => a.subpath == r.subpath && a.name == r.name) with
  | none => rw [hit] at found; cases found
  | some a =>
    rw [hit] at found
    obtain ⟨g,lookupG,_,law⟩ := publicAPI bound ok a (List.mem_of_find?_eq_some hit)
    change lookup i.graph.program a.target = some f at found
    cases Option.some.inj (lookupG.symm.trans found)
    obtain ⟨admission,calls,out,history,post,ran,_⟩ := law _ typed
    exact ⟨out,history,f,resolved,admission,calls,post,ran⟩

theorem sessions (bound : Bound raw i) (ok : Verified raw) (rs : List Request)
    (inputs : ∀ r ∈ rs, Ready i r) : ∃ observations, Session i rs observations := by
  induction rs with
  | nil => exact ⟨[],.done⟩
  | cons r rs ih =>
    obtain ⟨out,tr,ran⟩ := ready bound ok (inputs r (.head _))
    obtain ⟨tail,rest⟩ := ih (fun x h => inputs x (.tail _ h))
    exact ⟨(out,tr)::tail,.call ran rest⟩

theorem answersUnique (x : Answers i r a tr) (y : Answers i r b tr') :
    a = b ∧ tr = tr' := by
  obtain ⟨f,fx,_,_,_,one⟩ := x
  obtain ⟨g,fy,_,_,_,two⟩ := y
  cases Option.some.inj (fx.symm.trans fy)
  exact deterministic one two

theorem sessionsUnique (one : Session i rs xs) (two : Session i rs ys) : xs = ys := by
  induction one generalizing ys with
  | done => cases two; rfl
  | call a _ ih =>
    cases two with
    | call b rest =>
      obtain ⟨rfl,rfl⟩ := answersUnique a b
      rw [ih rest]

end JsProof.Package
