// A single one-way agent policy change in a disposable Node process.
// No guest Script can call the extension or select the V8 permission.
#include <node.h>
#include <v8.h>

namespace {
using namespace v8;

void Reject(Isolate* isolate, const char* message) {
  Local<String> text;
  if (String::NewFromUtf8(isolate, message).ToLocal(&text))
    isolate->ThrowException(Exception::TypeError(text));
}

void Disable(const FunctionCallbackInfo<Value>& args) {
  auto* isolate = args.GetIsolate();
  auto current = isolate->GetCurrentContext();
  auto once = args.Data().As<Object>();
  Local<Context> owner;
  if (args.Length() != 0 || args.IsConstructCall() ||
      !once->GetCreationContext(isolate).ToLocal(&owner) || owner != current)
    return Reject(isolate, "Expected an argument-free host call");

  // The marker is private callback data, scoped to this addon's instance.
  auto used = String::NewFromUtf8Literal(isolate, "used");
  if (once->HasOwnProperty(current, used).FromMaybe(true) ||
      !once->CreateDataProperty(current, used, True(isolate)).FromMaybe(false))
    return Reject(isolate, "Atomics.wait was already disabled");

  isolate->SetAllowAtomicsWait(false);
  args.GetReturnValue().Set(true);
}

void Init(Local<Object> exports, Local<Value>, Local<Context> context, void*) {
  auto* isolate = Isolate::GetCurrent();
  Local<Function> disable;
  if (!Function::New(context, Disable, Object::New(isolate), 0, ConstructorBehavior::kThrow)
           .ToLocal(&disable)) return;
  const bool added =
      exports->CreateDataProperty(context, String::NewFromUtf8Literal(isolate, "disable"),
                                  disable).FromMaybe(false) &&
      exports->CreateDataProperty(context, String::NewFromUtf8Literal(isolate, "node"),
                                  String::NewFromUtf8Literal(isolate, NODE_VERSION)).FromMaybe(false) &&
      exports->CreateDataProperty(context, String::NewFromUtf8Literal(isolate, "abi"),
                                  Integer::New(isolate, NODE_MODULE_VERSION)).FromMaybe(false);
  if (!added) Reject(isolate, "Cannot export Atomics policy");
}
}  // namespace

NODE_MODULE_CONTEXT_AWARE(atomic_permit, Init)
