import Test262AsyncGeneratorGetterBarrier

/-!
The snapshots only cache the fields read by later steps. Each equality is checked against the actual interpreter from its preceding state, including the promise table and all allocation and resolution tokens. The exact existing event log is retained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open Values
open PromiseMethod (Job)

def generatorYield := reaction 1 Async.unitResult
def returnRequest := reaction 3 (nextResult 1)
def catchReturn (v : Datum) := reaction 6 (.fulfilled (.scalar v))
def assimilate := PromiseMethod.deferredJob 3 (.promise 6) .builtin
def forward : Job := (.forward ⟨3,8⟩ ⟨8,9⟩,nextResult 6)

def rescued (src : Poison) (skip v : Datum) (last : Expected) (msg : Text) : Program :=
  ⟨src,.yielding skip v last,msg⟩


abbrev Table := List (Nat × Async.Promise PromiseMethod.Tag)

def saved (actual : State) (fresh tokens : Nat) (claimed : List Nat) (table : Table)
    (queue : List Job) (client : Client) : State :=
  let w : PromiseMethod.World := { tasks := { fresh,table,queue }, nextPair := tokens, claimed,trace := actual.world.trace }
  ⟨w,client⟩

def yielded (p : Program) : State :=
  let t := leap p p.first generatorYield
  saved t 6 6 [1,2,0] ((1,.settled (nextResult 1)) :: p.first.world.tasks.table)
    [returnRequest] { heap := installed,result := some ⟨1,.undef,false⟩ }

def catching (p : Program) (v : Datum) : State :=
  let t := leap p (yielded p) returnRequest
  let table := [(7,Async.Promise.settled (α := PromiseMethod.Tag) (.fulfilled (.scalar v))),
    (7,.pending []),(6,.pending [])] ++ (yielded p).world.tasks.table
  saved t 8 8 [3,7,1,2,0] table [catchReturn v,assimilate]
    {heap := invoked p.source.message,caught := some 5}

def returned (p : Program) (v : Datum) : State :=
  let s := catching p v
  let t := leap p s (catchReturn v)
  saved t 8 8 [6,3,7,1,2,0] ((6,.settled (nextResult 6)) :: s.world.tasks.table)
    [assimilate] {s.client with result := some ⟨6,v,true⟩}

def attached (p : Program) (v : Datum) : State :=
  let s := returned p v
  let t := leap p s assimilate
  saved t 9 10 [6,3,7,1,2,0] ((8,.pending []) :: s.world.tasks.table)
    [forward] s.client

def recovered (p : Program) (v : Datum) : State :=
  let s := attached p v
  let t := leap p s forward
  let table := (8,Async.Promise.settled (α := PromiseMethod.Tag) Async.unitResult) ::
    (3,.settled (nextResult 6)) :: s.world.tasks.table
  saved t 9 10 [9,8,6,3,7,1,2,0] table [reaction 4 (nextResult 6)] s.client

variable (src : Poison) (skip v : Datum) (last : Expected) (msg : Text)

theorem first_yield :
    let p := rescued src skip v last msg
    handle p (pop p.first) generatorYield = some (yielded p) := rfl

theorem abrupt_lookup :
    let p := rescued src skip v last msg
    handle p (pop (yielded p)) returnRequest = some (catching p v) := rfl

theorem local_return :
    let p := rescued src skip v last msg
    handle p (pop (catching p v)) (catchReturn v) = some (returned p v) := rfl

theorem dispatched :
    let p := rescued src skip v last msg
    handle p (pop (returned p v)) assimilate = some (attached p v) := rfl

theorem forwarded :
    let p := rescued src skip v last msg
    handle p (pop (attached p v)) forward = some (recovered p v) := rfl

end JsProof.Test262.AsyncGeneratorGetter
