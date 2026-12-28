import Test262LiteralSuperReference

/-!
The super operation either precedes suspension as a default initializer or takes place after next. The single-request driver distinguishes a value yielded with done=false from a final return with done=true. The latter two labels refer to the generated iterator result itself.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSuper
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Kind Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)

def perform (h : Store) (home : ObjectId) (self : V) (strict : Bool) (args : List V)
    (op : Operation) : Option (V × Store) := do
  let s := log h (.evaluated home self)
  let result : Option (Objects.Outcome Memory V) := match op,args with
    | .value,[] => superRead s home self "toString"
    | .getter,[] => superRead s home self "x"
    | .setter,[v] => superWrite s strict home self v
    | .method,_ => superCall s home self args
    | _,_ => none
  let (.normal v,t) ← result | none
  guard t.extra.valid
  pure (v,t)

structure Frame where
  id : ObjectId
  home : ObjectId
  self : V
  strict : Bool
  kind : LiteralMethod.Kind
  body : Target
  args : List V

def frame (h : Store) (i receiver : ObjectId) (args : List V) : Option Frame := do
  let c ← retrieve i h.extra.methods
  let .inheritFrom t := c.body | none
  let self := AsyncActivation.bindThis LiteralMethod.globalId c.strict (.explicit receiver)
  pure ⟨i,c.home,self,c.strict,c.kind,t,args⟩

theorem framed {h i receiver args f} (ok : frame h i receiver args = some f) :
    f.self = .object receiver ∧ f.args = args ∧
    ∃ c, retrieve i h.extra.methods = some c ∧ c.body = .inheritFrom f.body ∧
      f.home = c.home ∧ f.id = i ∧ f.strict = c.strict ∧ f.kind = c.kind := by
  obtain ⟨c,found,ok⟩ := unpack ok
  cases body : c.body with
  | base => rw [body] at ok; cases ok
  | inheritFrom t =>
    rw [body] at ok
    cases ok
    exact ⟨rfl,rfl,c,found,body,rfl,rfl,rfl,rfl⟩

def Frame.read (f : Frame) (h : Store) :=
  perform h f.home f.self f.strict f.args f.body.op

def enter (f : Frame) (h : Store) : Option (Option V × Store) :=
  if f.body.parameter then do
    guard f.args.isEmpty
    let (v,u) ← f.read h
    pure (some v,u)
  else some (none,h)

def execute (f : Frame) (h : Store) : Option V → Option (V × Store)
  | some v => some (v,h)
  | none => f.read h

theorem by_parameter {f : Frame} {h u v} (mode : f.body.parameter = true)
    (missing : f.args = []) (done : f.read h = some (v,u)) :
    enter f h = some (some v,u) ∧ ∀ t, execute f t (some v) = some (v,t) := by
  rw [enter,mode,ite_eq_left rfl,missing]
  exact ⟨repack (x := ()) rfl (repack done rfl),fun _ => rfl⟩

theorem by_body {f : Frame} (mode : f.body.parameter = false) (h : Store) :
    enter f h = some (none,h) ∧ ∀ t, execute f t none = f.read t := by
  rw [enter,mode]
  exact ⟨rfl,fun _ => rfl⟩

def pause (f : Frame) (h : Store) : Option (ObjectId × Store) := do
  let .object proto ← LiteralMethod.value h f.id (key "prototype") | none
  let (i,u) := h.allocate {prototype := some proto}
  pure (i,log u (.suspended i))

def resume (f : Frame) (h : Store) (iterator : ObjectId) (saved : Option V) :
    Option (V × Store) := do
  let (.object next,t) ← plain h iterator (key "next") | none
  guard (next == GeneratorMeta.Method.next.id)
  let (v,u) ← execute f (log t (.request iterator)) saved
  let done := !f.body.yields
  let (obj,w) := u.allocate (GeneratorMeta.resultObject v done)
  plain (log w (.result obj done)) obj (key "value")

theorem resumed {f h i saved v t} (ok : resume f h i saved = some (v,t)) :
    ∃ u x w, plain h i (key "next") = some (.object GeneratorMeta.Method.next.id,u) ∧
      execute f (log u (.request i)) saved = some (x,w) ∧
      ∃ id heap, w.allocate (GeneratorMeta.resultObject x (!f.body.yields)) = (id,heap) ∧
        plain (log heap (.result id (!f.body.yields))) id (key "value") = some (v,t) := by
  obtain ⟨⟨method,u⟩,got,ok⟩ := unpack ok
  cases method with
  | object id =>
    obtain ⟨_,eq,body⟩ := unpack ok
    obtain ⟨⟨x,w⟩,ran,last⟩ := unpack body
    have next := Nat.eq_of_beq_eq_true (GeneratorMeta.guarded eq)
    subst id
    exact ⟨u,x,w,got,ran,_,_,rfl,last⟩
  | _ => cases ok

def runFrame (f : Frame) (h : Store) : Option (V × Store) := do
  let (saved,u) ← enter f h
  if f.kind == .generator then do
    let (iterator,t) ← pause f u
    resume f t iterator saved
  else execute f u saved

def invoke (h : Store) (i receiver : ObjectId) (args : List V) : Option (V × Store) := do
  runFrame (← frame h i receiver args) h

theorem earlier {f : Frame} {h t x} (init : f.body.parameter = true) (args : f.args = [])
    (gen : f.kind = .generator) (done : f.read h = some (x,t)) :
    runFrame f h = (pause f t >>= fun (i,u) => resume f u i (some x)) := by
  rw [runFrame,(by_parameter init args done).1,gen]
  rfl

theorem later {f : Frame} (body : f.body.parameter = false) (gen : f.kind = .generator)
    (h : Store) :
    runFrame f h = (pause f h >>= fun (i,u) => resume f u i none) := by
  rw [runFrame,(by_body body h).1,gen]
  rfl

end JsProof.Test262.LiteralSuper
