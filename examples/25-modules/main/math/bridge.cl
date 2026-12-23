;; A public face for one deliberately selected private parent definition.
;; The child imports its own dependencies; no parent's imports are inherited.
;; super names this module's parent, main.math. A direct (super/offset 40)
;; also calls the parent's definition, without installing a bare offset.
(import [primitives [add-i64]])
(import [super [offset]])
(export [super [offset]])
