import Test262AsyncPromiseResolveJob

/-!
Executors run synchronously. An immediate assignment precedes storing the new Promise into the Script binding. A deferred one uses an escaped function, after observer registration and a possible earlier call. The helper attaches to the returned promise of a closed test body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseResolve
open PromiseMethod

def doneWatch : Watch := ⟨[],.done,.done,false,none,false⟩

def helperLink : Link :=
  .thenPair (.callback [.report PromiseMethod.undefined]) .done

def register (s : World) (id : Nat) (o : Watch) : Option (Inspection × World) := do
  let (watched,w) ← chain s id o.before
  let t ← connect w watched (.thenPair o.fulfilled o.rejected)
  let seen : Inspection := ⟨watched,w.fresh,o.expectRejection,o.lateWarning⟩
  if o.helper then return (seen,← connect t w.fresh.dest helperLink)
  return (seen,t)

def prepare (s : World) (species : Bool) : Option (Hooks × World) := do
  if !species then return ({},s)
  let .promise id ← s.read "thenable" | none
  guard (s.original id)
  let .object _ ← s.read "value" | none
  -- The constructor data property holds a fresh unaliased ordinary
  -- object. Its sole observer reads Symbol.species, which always throws.
  return (⟨some id,none⟩,{ s with nextObject := s.nextObject+1 })

def replace (s : World) (h : Hooks) (enabled : Bool) : Option (Hooks × World) := do
  if !enabled then return (h,s)
  let .promise id ← s.read "thenable" | none
  let .callable (.custom (_ :: _)) := s.getThen (.promise id) | none
  guard (decide (s.read "lateCallCount" = some (number 0)))
  return ({ h with late := some id }, install s (.promise id) (.callable (.custom [])))

def override (s : World) (custom : Option (List Call)) : Option World :=
  match custom with
  | none => some s
  | some body => execute s (.overrideThen "thenable" body)

def priorCall (s : World) (before : Option (String × PromiseMethod.Expr)) : Option World :=
  match before with
  | none => some s
  | some (name,x) => execute s (.invoke name x)

def external (s : World) (name : String) (cap : Pair) (x : PromiseMethod.Expr) :
    Option Request := do
  let .resolver saved reject ← PromiseMethod.lookup name s.globals | none
  guard (decide (saved = cap))
  return ⟨reject,x⟩

def assertion (s : World) (expected : Values.Datum) : Option (Bool × World) := do
  let (ok,t) ← s.test {} (.same (.read "returnValue") (.literal expected))
  return (ok,t.check ok)

def immediateEntry (s : World) (h : Hooks) (name : String) (o : Watch)
    (expected : Values.Datum) (call : Request) (update : Bool) : Option Launch := do
  let r ← assign s.allocate s.fresh call
  let t ← r.written.put name (.value (.promise s.fresh.dest))
  let (ok,u) ← assertion t expected
  if !ok then return .assertion r u
  let (hooks,v) ← replace u h update
  let (info,w) ← register v s.fresh.dest o
  return .ready ⟨⟨s.fresh,info,hooks,some r⟩,w⟩

def deferredEntry (s : World) (h : Hooks) (name : String) (o : Watch)
    (expected : Values.Datum) (save : List Call) (custom : Option (List Call))
    (prior : Option (String × PromiseMethod.Expr)) (saved : String)
    (x : PromiseMethod.Expr) : Option Launch := do
  let t ← execute s (.chain (.construct save) [] (some name))
  let u ← override t custom
  let (info,v) ← register u s.fresh.dest o
  let w ← priorCall v prior
  let call ← external w saved s.fresh x
  let r ← assign w s.fresh call
  let (ok,y) ← assertion r.written expected
  if !ok then return .assertion r y
  return .ready ⟨⟨s.fresh,info,h,some r⟩,y⟩

def enter (s : World) (h : Hooks) : Entry → Option Launch
  | .named code => do
    let (id,t) ← start s (.construct code)
    let (info,w) ← register t id doneWatch
    return .ready ⟨⟨s.fresh,info,h,none⟩,w⟩
  | .assigned name timing expected o => do
    let u ← execute s (.reserve name)
    match timing with
    | .immediate call update => immediateEntry u h name o expected call update
    | .deferred save custom prior saved x =>
        deferredEntry u h name o expected save custom prior saved x

def File.launch (p : File) : Option Launch := do
  let s ← scriptRun {} p.setup
  let (h,t) ← prepare s p.species
  enter t h p.entry

end JsProof.Test262.AsyncPromiseResolve
