;; A public face for one deliberately selected private parent definition.
;; The child imports its own dependencies; no parent's imports are inherited.
(import [primitives [add-i64]])
(import [super [offset]])
(export [super [offset]])
