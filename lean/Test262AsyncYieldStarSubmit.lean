import Test262AsyncYieldStarModel

/-!
Async-from-sync extracts done and value before its first queue operation. Direct async iteration instead awaits an ordinary or thenable object before extraction. The nested callback installation follows the entire synchronous prefix of each submission.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
def awaitInner (p : Program) (d : Data) (fresh req id : Nat) : Transition := do
  if d.binding.asyncMode then
    let (thenValue,h) ← read p.setup d.heap id (key "then")
    let d := {d with heap := h}
    match thenValue with
    | .primitive .undef =>
      return (d,[.alloc,.settle fresh (.fulfilled (.object id)),.on fresh (.inner req none)])
    | .object fn =>
      let index := if d.heap.extra.count == 1 then 0 else 2
      return (d,[.alloc,.post fresh id fn index,.on fresh (.inner req none)])
    | _ => none
  else
    let (reply,h) ← inspect p.setup d.heap id
    let ops := awaited (fresh+1) (.text reply.value) (.wrap fresh req reply.value)
    return ({d with heap := h}, .alloc :: ops ++ [.on fresh (.inner req (some reply))])

def delegate (p : Program) (d : Data) (fresh req : Nat) (op : Method)
    (v : Values.Datum) : Transition := do
  let (id,h) ← invoke p.setup d.heap d.binding op v
  awaitInner p {d with heap := h} fresh req id

def begin (p : Program) (d : Data) (req : Nat) (r : Request) : Transition := do
  let v := forwarded d.requests.isEmpty r
  if r.method == .leave then
    return (d,awaited (req+1) v (.resumeReturn req))
  delegate p d (req+1) req r.method v

def submit (p : Program) (d : Data) (fresh : Nat) (r : Round) (rest : List Round) :
    Transition := do
  guard (d.phase = .suspended ∧ d.active.isNone)
  let active : Active := ⟨fresh,r,rest,none⟩
  let (next,ops) ← begin p {d with phase := .executing,active := some active} fresh r.request
  let child := Op.fresh ops (fresh + 1)
  let callbacks := [Op.alloc,.on fresh (.observer fresh child),
    .alloc,.on child (.finish (child+1) rest.isEmpty)]
  return ({next with requests := d.requests ++ [r.request]}, .alloc :: ops ++ callbacks)

def initial (p : Program) : Transition := do
  let selection ← AsyncDelegate.select p.form
  guard (selection = p.form.selection)
  let r :: more := p.rounds | none
  guard (r.request.method = .next)
  let start := p.setup.heap
  guard (start.extra.events.length = p.initialSize)
  let (binding,h) ← obtain p.setup (emit start {name := p.body.before})
  let (d,ops) ← submit p {heap := h,binding} 0 r more
  guard (p.calls = 1)
  return (d.note,ops)

end JsProof.Test262.AsyncYieldStar
