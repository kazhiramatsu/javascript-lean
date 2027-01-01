import FlowClassBindingsOpen

/-! Installing a closure and calling it are separate transitions.
    A parent read can observe the temporal dead zone. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

variable {s t : State}

def stamp (a : Stamp) : Task Unit := .read fun s =>
  if !s.captured .inside a.name then assign a.name (.closure ⟨.inside,a.probe⟩)
  else .blocked "capture would write the uninitialized binding"

theorem stamp_iff {a} :
    Runs machine (stamp a) s () t ↔ a.install s = some t := by
  rw [stamp,Runs.read_iff,Stamp.install]
  dsimp only [guard]
  split
  · exact assign_iff
  · exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩

def heritage : Heritage → Task Unit
  | .absent => .done ()
  | .closures a b => (stamp a).bind fun _ => stamp b
  | .parent x => (get .inside x).bind fun
    | .value (.parent k v) => update fun s => {s with inherited := some (k,v)}
    | _ => .blocked "missing parent or uninitialized class name"

theorem heritage_iff {h} :
    Runs machine (heritage h) s () t ↔ Entered s h t := by
  constructor
  · intro run
    cases h with
    | absent => cases run; exact .base
    | closures =>
      obtain ⟨⟨⟩,_,one,two⟩ := Runs.bind_iff.mp run
      exact .closures (stamp_iff.mp one) (stamp_iff.mp two)
    | parent =>
      obtain ⟨answer,_,got,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨read,rfl⟩ := (get_iff _ _).mp got
      cases answer with
      | value v =>
        cases v with
        | parent =>
          cases update_iff.mp rest
          exact .parent read
        | _ => cases rest
      | _ => cases rest
  · intro ok
    cases ok with
    | base => exact .done
    | closures a b => exact Runs.bind_iff.mpr ⟨(),_,stamp_iff.mpr a,stamp_iff.mpr b⟩
    | parent got =>
      exact Runs.bind_iff.mpr ⟨_,_,(get_iff _ _).mpr ⟨got,rfl⟩,update_iff.mpr rfl⟩

def method (key : String) (p : Probe) : Task Unit :=
  update fun s => {s with methods := s.methods ++ [(key,⟨.inside,p⟩)]}

def methods : List Element → Task Unit
  | [] => .done ()
  | .method key p :: rest => (method key p).bind fun _ => methods rest
  | _ :: rest => methods rest

theorem methods_iff {ms} :
    Runs machine (methods ms) s () t ↔ {s with methods := s.methods ++ methodTable ms} = t := by
  induction ms generalizing s with
  | nil => rw [methods,Runs.done_iff,and_iff_right rfl,methodTable,List.append_nil]
  | cons m ms ih =>
    cases m with
    | method =>
      rw [methods,method,update_bind,ih]
      dsimp only
      rw [List.append_assoc]
      rfl
    | _ => exact ih

def activate (d : Definition) : Task Unit :=
  (update fun s => {s with methods := []}).bind fun _ =>
  (methods d.members).bind fun _ => update State.initialize

theorem initialize_iff {d} :
    Runs machine (activate d) s () t ↔ d.initialize s = t := by
  rw [activate,update_bind,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,run,last⟩
    cases methods_iff.mp run
    rw [update_iff] at last
    exact last
  · exact fun eq => ⟨(),_,methods_iff.mpr rfl,update_iff.mpr eq⟩

def prepare (d : Definition) : Task Unit :=
  (openClass d.base.globals d.form.inner).bind fun _ =>
  (heritage d.heritage).bind fun _ => activate d

theorem prepared_iff {d} : Runs machine (prepare d) {} () t ↔ Prepared d t := by
  rw [prepare,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,start,more⟩
    obtain ⟨⟨⟩,u,ran,last⟩ := Runs.bind_iff.mp more
    cases open_iff.mp start
    cases initialize_iff.mp last
    have ok : Entered d.start d.heritage u := heritage_iff.mp ran
    exact ⟨u,ok,rfl,ok.names.2,ok.names.1,rfl,rfl⟩
  · rintro ⟨_,ran,rfl,_⟩
    exact ⟨(),_,open_iff.mpr rfl,
      Runs.bind_iff.mpr ⟨(),_,heritage_iff.mpr ran,initialize_iff.mpr rfl⟩⟩

end JsProof.Test262.ClassBindings.BindingFlow
