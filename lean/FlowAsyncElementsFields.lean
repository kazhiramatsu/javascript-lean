import FlowAsyncElementsUpdates

/-! Build the immutable bindings before resolving computed keys.
    Static fields run after method installation. Instance fields run
    after the constructor returns a receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

variable {h t u : Store}

def bindings (env : Fields.Env) : List Fields.Binding → ProgramStep Fields.Env
  | [] => .done env
  | b :: rest =>
    if Classes.lookup b.name env = none then
      .read fun s =>
        let next := Fields.extend env s b
        .write next.2 (bindings next.1 rest)
    else .blocked "duplicate class binding"

theorem bindings_exact (env : Fields.Env) (xs : List Fields.Binding) :
    At (bindings env xs) h (Fields.bindings env h xs) := by
  induction xs generalizing h env with
  | nil => exact At.done
  | cons x xs ih =>
    rw [bindings,Fields.bindings]
    split
    · exact At.read (At.write (ih _))
    · exact At.blocked

def field (flag : Bool) (id : ObjectId) (x : Fields.Resolved) : ProgramStep Unit :=
  if x.isStatic = flag then
    fetch (fun s => s.node id) fun o =>
      if Fields.allowed o x.key then
        .read fun s => .write (s.setNode id (o.put x.key (.fresh x.value))) (.done ())
      else .blocked "field cannot be defined"
  else .done ()

def fields (flag : Bool) (id : ObjectId) := Flow.Series.compile (field flag id)

theorem field_exact (flag : Bool) (id : ObjectId) (x : Fields.Resolved) :
    Updates (field flag id x) h
      (if x.isStatic = flag then Fields.create h id x.key x.value else some h) := by
  rw [field]
  split
  · rw [Fields.create]
    apply Updates.read
    apply Updates.choose
    intro o
    split
    · exact Updates.read (Updates.write Updates.done)
    · exact Updates.blocked
  · exact Updates.done

theorem fields_exact (flag : Bool) (id : ObjectId) (xs : List Fields.Resolved) :
    Updates (fields flag id xs) h (Fields.applyFields flag id h xs) := by
  induction xs generalizing h with
  | nil => exact Updates.done
  | cons x xs ih =>
    rw [Fields.applyFields]
    have step : Updates (field flag id x) h
        (if x.isStatic = flag then Fields.create h id x.key x.value else some h) := field_exact _ _ _
    split
    next hit =>
      rw [ite_eq_left hit] at step
      intro t
      exact Updates.follow (k:=fun _ => fields flag id xs)
        (op:=fun w => Fields.applyFields flag id w xs) step fun _ => ih
    next miss =>
      rw [ite_eq_right miss] at step
      intro t
      rw [fields,Flow.Series.cons]
      constructor
      · rintro ⟨_,one,rest⟩
        cases step.mp one
        exact (ih (h:=h)).mp rest
      · exact fun ok => ⟨_,step.mpr rfl,(ih (h:=h)).mpr ok⟩

theorem initialized {flag : Bool} {id : ObjectId} {xs : List Fields.Resolved} :
    Runs machine (fields flag id xs) h () t ↔ Fields.Initializes flag id h xs t :=
  (fields_exact _ _ _).trans Fields.initialize_iff

theorem fields_append {flag : Bool} {id : ObjectId} {xs ys : List Fields.Resolved} :
    Runs machine (fields flag id (xs ++ ys)) h () t ↔
      ∃ mid, Runs machine (fields flag id xs) h () mid ∧ Runs machine (fields flag id ys) mid () t :=
  Flow.Series.append

def instantiate (env : Fields.Env) (name : String) (xs : List Fields.Resolved) :
    Option String → ProgramStep Unit
  | none => .done ()
  | some localName =>
    require (Classes.lookup localName env = none) <|
      Flow.ObjectEffect.normal (make 1 name) fun id =>
        (fields false id xs).bind fun _ =>
          .read fun s => .write (Fields.remember s localName id) (.done ())

theorem instantiate_iff {env : Fields.Env} {name : String} {xs : List Fields.Resolved}
    {localName : Option String} :
    Runs machine (instantiate env name xs localName) h () t ↔
      Fields.Instantiated env name h xs localName t := by
  constructor
  · intro run
    cases localName with
    | none => cases run; exact .skip
    | some n =>
      rw [instantiate,require] at run
      split at run
      next clear =>
        obtain ⟨id,next,made,rest⟩ := Flow.ObjectEffect.normal_iff.mp run
        obtain ⟨_,_,created,endState⟩ := Runs.bind_iff.mp rest
        rw [Runs.read_iff,Runs.write_iff] at endState
        cases endState
        exact .make clear ((make_iff _ _).mp made) (initialized.mp created)
      · cases run
  · intro ok
    cases ok with
    | skip => exact .done
    | make clear made initializedFields =>
      rw [instantiate,require,ite_eq_left clear]
      exact Flow.ObjectEffect.normal_iff.mpr
        ⟨_,_,(make_iff _ _).mpr made,Runs.bind_iff.mpr
          ⟨(),_,initialized.mpr initializedFields,.read (.write .done)⟩⟩

theorem instantiate_exact (env : Fields.Env) (name : String) (xs : List Fields.Resolved)
    (localName : Option String) :
    Updates (instantiate env name xs localName) h (Fields.instantiate env name h xs localName) := by
  intro t
  rw [instantiate_iff]
  constructor
  · intro ok
    cases ok with
    | skip => rfl
    | make clear made final =>
      rw [Fields.instantiate]
      apply following (show guard _ = (some () : Option Unit) from
        by rw [guard,ite_eq_left clear]; rfl)
      apply following made
      exact following (Fields.initialize_iff.mpr final) rfl
  · exact Fields.instantiated

end JsProof.Test262.AsyncElementsComposition
