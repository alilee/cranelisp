(import [prelude []])

(mod syntax)
(mod io)
(mod tracing)

(export [core.syntax [make-def-name slist]])
(export [core.io [>> map-io when-io unless-io sequence-io race timeout]])
;; `trace` is a root special form (no import/export needed); only the Trace ADT
;; + accessors + display fns flow through core.tracing.
(export [core.tracing [Trace TraceCall name params result children nanos
               trace-call-string trace-show trace-show-tree]])
