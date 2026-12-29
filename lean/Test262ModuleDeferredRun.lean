import Test262ModuleDeferredSyntax

/-!
Namespace operations between two log observations. In a derived
constructor, the ordinary super base and the namespace receiver are
distinct. A public field uses CreateDataPropertyOrThrow. A super write
first looks up the receiver descriptor. Direct assignment instead calls
the namespace's [[Set]], which always rejects.

Only the private-field probe assumes the separate TC39 proposal
nonextensible-applies-to-private. It is checked against its own feature.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleDeferred
open ModuleLive ModuleNamespace
open Values

variable {σ α : Type}

def ignoreValue (f : Action σ α) : Action σ Unit := next f fun _ => finish ()

def checked (f : Action σ Bool) : Action σ Unit :=
  next f fun accepted => if accepted then finish () else raise .typeError

/-- try { ... } catch (_) {} preserves effects of the failed operation. -/
def caught (f : Action σ Unit) : Action σ Unit := fun c =>
  let (_,d) := f c
  (.ok (),d)

def addPrivate (extensible already : Bool) : Result Bool :=
  if !extensible || already then .error .typeError else .ok true

def privateProbe (owner : String) : Action σ Unit :=
  let before := false
  match addPrivate (extensible owner) before with
  | .error .typeError => if before then raise .test else finish ()
  | _ => raise .test

def reflectOp (owner : String) : Probe → Action σ Unit
  | .prototype => ignoreValue (finish (prototype owner))
  | .extensible => ignoreValue (finish (extensible owner))
  | .prevent => checked (finish (preventExtensions owner))
  | .changeProto =>
    -- Reflect returns the Boolean completion. Neither rejection throws.
    match setPrototype owner false true, setPrototype owner false false with
    | some (.ok _), some (.ok _) => finish ()
    | _,_ => raise .test
  | .privateField => privateProbe owner

def keyPart : KeyList → List Key → List Key
  | .all => id
  | .names => List.filter (fun k => match k with | .name _ => true | _ => false)
  | .symbols => List.filter (fun k => match k with | .name _ => false | _ => true)

def numeric (n : Nat) : V := .scalar (.number (.ofNat n))

/-- In the inherited and method cases the lookup starts at the same
    namespace. The only ordinary receiver is fresh and owns no tested key.
    The admitted property names exclude inherited setters on Object.prototype. -/
def execute (m : Linked σ) (owner : String) : Operation → Action σ Unit
  | .reflect q => reflectOp owner q
  | .ownKeys part => next (keys m) fun xs => ignoreValue (finish (keyPart part xs))
  | .read _ k => ignoreValue (get m k)
  | .contains _ k => ignoreValue (ModuleDeferred.has m k)
  | .descriptor k => ignoreValue (ModuleDeferred.own m k)
  | .remove k => caught (checked (deleteKey m k))
  | .assign k text => caught (checked (setKey m k (.scalar (.text text))))
  | .define k text => caught (checked (defineOwn m k {value := some (.scalar (.text text))}))
  | .field k n => caught (checked (createData m k (numeric n)))
  | .superSet k n => caught (checked (receiverSet m k (numeric n)))

def Operation.requiresPrivate : Operation → Bool
  | .reflect .privateField => true
  | _ => false

abbrev Log := List Text

def Declaration.name : Declaration → String
  | .exported _ => "exported"
  | .thenFunction => "then"

/-- No body can call the fixture's function. Even descriptor and super
    reads of "then" bypass this binding. No substitute function value
    is used for it. -/
def Dependency.linked (d : Dependency) : Linked Log where
  names := [d.decl.name]
  body log := (.ok (),log ++ [d.event])
  binding _ key :=
    match d.decl with
    | .exported n => if key == "exported" then .ok (numeric n) else .error .reference
    | .thenFunction => .error .reference

def Assertion.agrees (log : Log) : Assertion → Bool
  | .equal n => decide (log.length = n)
  | .greater n => decide (log.length > n)

theorem write_skips (m : Linked σ) (owner : String) (s : Cell σ) (k : Key) (v : Text) :
    execute m owner (.assign k v) s = (.ok (),s) := rfl

theorem indirect_read (m : Linked σ) (owner : String) (k : Key) (b : Base) :
    execute m owner (.read b k) = execute m owner (.read .direct k) := rfl

theorem listed_once (d : Dependency) (log : Log) :
    keys d.linked ⟨log,none⟩ =
      (.ok [.name d.decl.name,.tag],⟨log ++ [d.event],some (.ok ())⟩) ∧
    keys d.linked ⟨log,some (.ok ())⟩ =
      (.ok [.name d.decl.name,.tag],⟨log,some (.ok ())⟩) := ⟨rfl,rfl⟩

theorem missing_read (d : Dependency) (log : Log) :
    get d.linked (.name "notExported") ⟨log,none⟩ =
      (.ok undef,⟨log ++ [d.event],some (.ok ())⟩) := by
  cases d with
  | mk event decl => cases decl <;> rfl

theorem receiver_queries (d : Dependency) (log : Log) (v : V) :
    receiverSet d.linked (.name "notExported") v ⟨log,none⟩ =
      (.ok false,⟨log ++ [d.event],some (.ok ())⟩) := by
  cases d with
  | mk event decl => cases decl <;> rfl

theorem private_fails (owner : String) :
    addPrivate (extensible owner) false = .error .typeError := rfl

end JsProof.Test262.ModuleDeferred
