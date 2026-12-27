import Test262KeyedAdderIterator

/-!
The constructor obtains its adder by ordinary lookup. Only enabled
wrappers invoke a checked original method through Function.prototype.call.
Appending to the private logs precedes the insertion and survives failure.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedAdder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf Item Initial Source)
open KeyedConstructor (ErrorName)
open Keyed.Constructor (Context Origin End)
open ObjectBox (World)

def registered (h : Memory) (i : SymbolId) := (Symbols.keyFor h.extra.symbols i).isSome

def insert (ctx : Context) (h : Memory) (k v : V) : Response :=
  let r := Keyed.insert (registered h) ctx.kind ctx.self h.extra.table k v
  (r.reply,{h with extra := {h.extra with table := r.table,calls := h.extra.calls+1}})

def raise (h : Memory) (e : ErrorName) : Response :=
  let (id,t) := h.allocate KeyedTable.object
  (.throwValue (.object id),{t with extra := {t.extra with thrown := some (id,e)}})

def forward (m : Monitor) (v : V) : V :=
  match m with
  | .counter | .values => .undef
  | .entries | .pairs => v

def logged (ctx : Context) (h : Memory) (m : Monitor) (k v : V) : Memory :=
  let row : Row := ⟨m,ctx.self,k,forward m v⟩
  {h with extra := {h.extra with logs := h.extra.logs.record row}}

def finish (returns : Bool) (out : Response) : Response :=
  match out.1 with
  | .normal _ => if returns then out else (.normal .undef,out.2)
  | _ => out

def wrap (ctx : Context) (h : Memory) (m : Wrapper) (k v : V) : Response :=
  finish m.returns (insert ctx (logged ctx h m.monitor k v) k (forward m.monitor v))

def store (ctx : Context) (h : Memory) (fn : ObjectId) (k v : V) : Response :=
  if fn = native ctx.kind then insert ctx h k v
  else match h.extra.hook with
  | some (.wrap method m) => if fn = method then wrap ctx h m k v else bad h
  | _ => bad h

def noArgs (ctx : Context) (h : Memory) (fn : ObjectId) (self : V) : Response :=
  if fn = arrayValues then start h self
  else if fn = iteratorNext then resume h self
  else match h.extra.hook with
  | some (.getter method e) =>
    if fn = method ∧ self = .object ctx.self then raise h e else bad h
  | _ => bad h

def call (ctx : Context) : Calls Engine := fun fn self args h =>
  match args with
  | [] => noArgs ctx h fn self
  | [k] =>
    if self = .object ctx.self ∧ ctx.kind.paired = false then store ctx h fn k .undef else bad h
  | [k,v] =>
    if self = .object ctx.self ∧ ctx.kind.paired = true then store ctx h fn k v else bad h
  | _ => bad h

def callable (ctx : Context) (h : Memory) (fn : ObjectId) :=
  decide (fn = native ctx.kind ∨ fn = arrayValues ∨ fn = iteratorNext) ||
    h.extra.hook.any fun hook => decide (fn = hook.id)

def hooks (ctx : Context) : Assignment.Closing.Hooks Engine := ⟨call ctx,callable ctx⟩

theorem inserted (ctx : Context) (h : Memory) (k v : V) :
    Keyed.Executes (registered h) ctx.kind ctx.self h.extra.table (.store k v)
      ⟨(insert ctx h k v).1,(insert ctx h k v).2.extra.table⟩ :=
  Keyed.run_iff.mp rfl

theorem finish_state (returns : Bool) (out : Response) : (finish returns out).2 = out.2 := by
  cases out with
  | mk reply t => cases reply <;> cases returns <;> rfl

theorem recorded (ctx : Context) (h : Memory) (m : Wrapper) (k v : V) :
    (wrap ctx h m k v).2.extra.logs =
      h.extra.logs.record ⟨m.monitor,ctx.self,k,forward m.monitor v⟩ ∧
    (wrap ctx h m k v).2.extra.calls = h.extra.calls+1 := by
  rw [wrap,finish_state]
  exact ⟨rfl,rfl⟩

theorem pairs (ctx : Context) (h : Memory) (m : Wrapper) (k v : V)
    (monitor : m.monitor = .pairs) :
    let after := (wrap ctx h m k v).2.extra.logs
    after.results = h.extra.logs.results ++ [⟨.pairs,ctx.self,k,v⟩] ∧
    after.receivers = h.extra.logs.receivers ++ [ctx.self] ∧
    after.counter = h.extra.logs.counter.map Nat.succ := by
  have eq := (recorded ctx h m k v).1
  rw [monitor] at eq
  dsimp only
  rw [eq]
  exact ⟨rfl,rfl,rfl⟩

theorem badWeak (ctx : Context) (h : Memory) (m : Wrapper) (k v : V)
    (weak : ctx.kind.weak = true) (ineligible : Keyed.eligible (registered h) k = false) :
    (wrap ctx h m k v).1 = .typeError ∧
    (wrap ctx h m k v).2.extra.table = h.extra.table ∧
    (wrap ctx h m k v).2.extra.calls = h.extra.calls + 1 := by
  have eq := (Keyed.ineligible weak ineligible ctx.self h.extra.table (forward m.monitor v)).1
  unfold wrap insert
  change Keyed.insert (registered (logged ctx h m.monitor k v)) ctx.kind ctx.self
    (logged ctx h m.monitor k v).extra.table k (forward m.monitor v) = _ at eq
  rw [eq]
  exact ⟨rfl,rfl,rfl⟩
end JsProof.Test262.KeyedAdder
