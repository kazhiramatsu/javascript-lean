import Test262KeyedConstructorIterator

/-!
Resolve callbacks by object identity. Getter and method receivers are
checked at the call site. Reachable native adders perform the ordinary
slot operation, including weak-key eligibility.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedConstructor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf)

open Keyed.Constructor (Context)
open Assignment.Closing (Hooks)

def native (ctx : Context) := KeyedTable.fn ctx.kind (KeyedTable.adder ctx.kind)

def add (ctx : Context) (h : Memory) (k v : V) : Response :=
  let r := Keyed.insert (restore h).reg ctx.kind ctx.self h.extra.live k v
  (r.reply,{h with extra := {h.extra with live := r.table}})

def nativeCall (ctx : Context) (h : Memory) : List V → Response
  | [v] => if ctx.kind.paired then stuck h else add ctx h v v
  | [k,v] => if ctx.kind.paired then add ctx h k v else stuck h
  | _ => stuck h

def getterMatches (fn : ObjectId) (self : V) (a : Access) : Bool :=
  decide (a.method = fn ∧ self = .object a.item)

def nullary (s : Scope) (h : Memory) (fn : ObjectId) (self : V) : Response := Id.run do
  if s.source.method = some fn ∧ self = .object s.source.id then
    if let .custom body on := s.factory then return openIterator h body on
    return stuck h
  if let some a := s.pair then
    if getterMatches fn self a then return raise h a.error
  if let some a := h.extra.valueGetter then
    if getterMatches fn self a then return raise h a.error
  if let some c := h.extra.cursor then
    if self = .object c.iterator then
      if fn = c.next then return pull s h c.body
      if c.closer = some fn then return finish h c.finish
  return stuck h

def adderCall (ctx : Context) (s : Scope) (h : Memory) (fn : ObjectId) (args : List V) :
    Response :=
  if fn = native ctx then nativeCall ctx h args else
    match s.adder with
    | none => stuck h
    | some (a,e) => if fn = a then raise h e else stuck h

def call (ctx : Context) (s : Scope) : Calls Registers := fun fn self args h =>
  if args.isEmpty then nullary s h fn self
  else if self = .object ctx.self then adderCall ctx s h fn args
  else stuck h

def callable (ctx : Context) (s : Scope) (h : Memory) (fn : ObjectId) : Bool :=
  decide (fn = native ctx) || decide (s.source.method = some fn) ||
    s.pair.any (fun a => decide (fn = a.method)) ||
    s.adder.any (fun a => decide (fn = a.1)) ||
    h.extra.valueGetter.any (fun a => decide (fn = a.method)) ||
    h.extra.cursor.any (fun a => decide (fn = a.next ∨ a.closer = some fn))

def hooks (ctx : Context) (s : Scope) : Hooks Registers := ⟨call ctx s,callable ctx s⟩

theorem add_executes (ctx : Context) (h : Memory) (k v : V) :
    Keyed.Executes (restore h).reg ctx.kind ctx.self h.extra.live (.store k v)
      ⟨(add ctx h k v).1,(add ctx h k v).2.extra.live⟩ :=
  Keyed.run_iff.mp rfl

theorem add_preserves (ctx : Context) (h : Memory) (k v : V)
    (ok : Keyed.Valid (restore h).reg ctx.kind h.extra.live) :
    Keyed.Valid (restore h).reg ctx.kind (add ctx h k v).2.extra.live :=
  (add_executes ctx h k v).preserves ok

theorem wrongReceiver {ctx : Context} (s : Scope) (h : Memory)
    (fn : ObjectId) {self : V} {args : List V} (nonempty : args.isEmpty = false)
    (wrong : self ≠ .object ctx.self) :
    (call ctx s fn self args h).2.extra.invalid = true := by
  rw [call,nonempty,ite_eq_right (by intro bad;cases bad),ite_eq_right wrong]
  rfl
end JsProof.Test262.KeyedConstructor
